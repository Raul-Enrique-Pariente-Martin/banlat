/-
Authors: Jesús Illescas-Fiorito, Raúl Enrique Pariente-Martín
-/

import BanLat.Examples.Lp.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Convergence in `Lp E p μ`

This file establishes the following results:
* For `0 < p ≤ ∞`, convergence to `g` in the quasi-norm topology of `Lp E p μ`
  is equivalent to `‖f i - g‖ₚ → 0` and implies convergence in measure.
* For `0 < p < ∞`, if `f n x → f_lim x` almost everywhere and
  `‖f n x‖ ≤ g x` almost everywhere for every `n`, with `g : Lp ℝ p μ`,
  then `‖f n - f_lim‖ₚ → 0`.
-/

open MeasureTheory Filter

open scoped ENNReal Topology

namespace MeasureTheory.Lp

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  {μ : Measure α} {p : ℝ≥0∞} [Fact (0 < p)]

/-- For `0 < p ≤ ∞`, a family `f : ι → Lp E p μ` converges to `g : Lp E p μ`
in quasi-norm if and only if `‖f i - g‖ₚ → 0`. -/
theorem tendsto_quasiLp_iff_tendsto_eLpNorm
    {ι : Type*} {l : Filter ι} (f : ι → Lp E p μ) (g : Lp E p μ) :
    Tendsto f l (@nhds (Lp E p μ) (IsQuasiSeminorm.topology (Lp E p μ)) g) ↔
      Tendsto (fun i ↦ eLpNorm (⇑(f i) - ⇑g) p μ) l (nhds 0) := by
  rw [IsQuasiSeminorm.tendsto_nhds_iff,
    ← ENNReal.tendsto_toReal_zero_iff (fun i ↦ (Lp.memLp (f i)).sub (Lp.memLp g) |>.ne)]
  have hnorm (i : ι) : (eLpNorm (⇑(f i) - ⇑g) p μ).toReal = ‖f i - g‖ :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae (coeFn_sub (f i) g)).symm
  simp_rw [hnorm, tendsto_order]
  exact (and_iff_right (fun a ha ↦ Eventually.of_forall fun i ↦
    ha.trans_le (IsQuasiSeminorm.norm_nonneg (f i - g)))).symm

/-- For `0 < p ≤ ∞` and `g ∈ Lᵖ(μ)`, convergence to the class
of `g` in quasi-norm is equivalent to `‖f i - g‖ₚ → 0`. -/
theorem tendsto_quasiLp_toLp_iff_tendsto_eLpNorm
    {ι : Type*} {l : Filter ι} (f : ι → Lp E p μ)
    (g : α → E) (hg : MemLp g p μ) :
    Tendsto f l
      (@nhds (Lp E p μ) (IsQuasiSeminorm.topology (Lp E p μ)) (hg.toLp g)) ↔
      Tendsto (fun i ↦ eLpNorm (⇑(f i) - g) p μ) l (nhds 0) := by
  exact (tendsto_quasiLp_iff_tendsto_eLpNorm f (hg.toLp g)).trans
    (Filter.tendsto_congr fun i ↦
      eLpNorm_congr_ae (EventuallyEq.rfl.sub hg.coeFn_toLp))

/-! ### Convergence in measure for `0 < p ≤ ∞` -/

/-- For `0 < p ≤ ∞`, convergence in quasi-norm, `‖f i - g‖ₚ → 0`,
implies convergence in measure. -/
theorem tendstoInMeasure_of_tendsto_quasiLp
    {ι : Type*} {f : ι → Lp E p μ} {g : Lp E p μ} {l : Filter ι}
    (hfg : Tendsto f l
      (@nhds (Lp E p μ) (IsQuasiSeminorm.topology (Lp E p μ)) g)) :
    TendstoInMeasure μ (fun i ↦ f i) l g := by
  exact tendstoInMeasure_of_tendsto_eLpNorm (Fact.out : 0 < p).ne'
    ((tendsto_quasiLp_iff_tendsto_eLpNorm f g).mp hfg)

/-! ### Dominated convergence for `0 < p < ∞` -/

/-- For `0 < p < ∞`, let `f n` and `f_lim` belong to `Lp E p μ`, where `E` is a
normed additive commutative group. If `f n x → f_lim x` almost everywhere and
`‖f n x‖ ≤ g x` almost everywhere for every `n`, with `g : Lp ℝ p μ`,
then the integral of `‖f n x - f_lim x‖ ^ p` tends to zero. -/
private lemma tendsto_lintegral_rpow_enorm_sub_of_dominated_convergence
    (hp : p ≠ ∞) {f : ℕ → Lp E p μ} {f_lim : Lp E p μ}
    (g : Lp ℝ p μ)
    (hbound : ∀ n, ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ g ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (nhds (f_lim ω))) :
    Tendsto (fun n ↦ ∫⁻ ω, ‖f n ω - f_lim ω‖ₑ ^ p.toReal ∂μ) atTop (nhds 0) := by
  let b : α → ℝ := fun ω ↦ ‖g ω‖ + ‖f_lim ω‖
  have hb : MemLp b p μ := (Lp.memLp g).norm.add (Lp.memLp f_lim).norm
  suffices h : Tendsto (fun n ↦ ∫⁻ ω, ‖f n ω - f_lim ω‖ₑ ^ p.toReal ∂μ)
      atTop (nhds (∫⁻ _ : α, (0 : ℝ≥0∞) ∂μ)) by
    simpa only [lintegral_zero] using h
  refine tendsto_lintegral_of_dominated_convergence' (fun ω ↦ ‖b ω‖ₑ ^ p.toReal)
    (fun n ↦ ((Lp.aestronglyMeasurable (f n)).sub
      (Lp.aestronglyMeasurable f_lim)).enorm.pow_const _)
    ?_ (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (Fact.out : 0 < p).ne' hp hb).ne ?_
  · refine fun n ↦ (hbound n).mono (fun ω hω ↦ ?_)
    refine ENNReal.rpow_le_rpow ?_ ENNReal.toReal_nonneg
    have hω' : ‖f n ω‖ ≤ ‖g ω‖ :=
      hω.trans (by simpa only [Real.norm_eq_abs] using le_abs_self (g ω))
    simpa only [← ofReal_norm, b,
      Real.norm_of_nonneg (add_nonneg (norm_nonneg (g ω)) (norm_nonneg (f_lim ω)))] using
      ENNReal.ofReal_le_ofReal ((norm_sub_le (f n ω) (f_lim ω)).trans
        (add_le_add hω' le_rfl))
  · filter_upwards [hlim] with ω hω
    have hzero : Tendsto (fun n ↦ ‖f n ω - f_lim ω‖ₑ) atTop (nhds 0) := by
      simpa only [Function.comp_def, sub_self, enorm_zero] using
        (continuous_enorm.tendsto (f_lim ω - f_lim ω)).comp
          (hω.sub tendsto_const_nhds)
    simpa only [Function.comp_def,
      ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos (Fact.out : 0 < p).ne' hp)] using
      ((@ENNReal.continuous_rpow_const p.toReal).tendsto (0 : ℝ≥0∞)).comp hzero

/-- For `0 < p < ∞`, let `f n` and `f_lim` belong to `Lp E p μ`, where `E` is a
normed additive commutative group. If `f n x → f_lim x` almost everywhere and
`‖f n x‖ ≤ g x` almost everywhere for every `n`, with `g : Lp ℝ p μ`,
then `‖f n - f_lim‖ₚ → 0`. -/
theorem tendsto_quasiLp_of_dominated_convergence
    (hp : p ≠ ∞) {f : ℕ → Lp E p μ} {f_lim : Lp E p μ}
    (g : Lp ℝ p μ)
    (hbound : ∀ n, ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ g ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (nhds (f_lim ω))) :
    Tendsto f atTop
      (@nhds (Lp E p μ) (IsQuasiSeminorm.topology (Lp E p μ)) f_lim) := by
  apply (tendsto_quasiLp_iff_tendsto_eLpNorm f f_lim).mpr
  have hI := tendsto_lintegral_rpow_enorm_sub_of_dominated_convergence hp g hbound hlim
  have hroot : Tendsto
      (fun n ↦ (∫⁻ ω, ‖f n ω - f_lim ω‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal))
      atTop (nhds ((0 : ℝ≥0∞) ^ (1 / p.toReal))) :=
    (ENNReal.continuous_rpow_const.tendsto 0).comp hI
  convert hroot using 1
  · exact funext fun n ↦ eLpNorm_eq_lintegral_rpow_enorm_toReal
      (Fact.out : 0 < p).ne' hp
      ((Lp.aestronglyMeasurable (f n)).sub (Lp.aestronglyMeasurable f_lim))
  · rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr
      (ENNReal.toReal_pos (Fact.out : 0 < p).ne' hp))]

end MeasureTheory.Lp

/-! ### Convergence in measure and lattice truncations in real `L¹`

Let `μ` be a finite measure and let `u` be a nonnegative element of real
`L¹(μ)`. If a sequence `(fₙ)` in `L¹(μ)` converges to zero in measure, then
the sequence `(|fₙ| ⊓ u)` converges to zero in the `L¹` norm.
-/

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- If a sequence `(fₙ)` in real `L¹(μ)` converges to zero in measure and
`|gₙ| ≤ |fₙ|` for every `n`, then `(gₙ)` also converges to zero in measure. -/
theorem tendstoInMeasure_zero_of_abs_le {f g : ℕ → Lp ℝ 1 μ}
    (hlim : TendstoInMeasure μ (fun n ↦ ⇑(f n)) atTop 0)
    (hle : ∀ n, |g n| ≤ |f n|) :
    TendstoInMeasure μ (fun n ↦ ⇑(g n)) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hlim ⊢
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hlim ⊢
  intro ε hε
  refine tendsto_nhds_bot_mono (hlim ε hε) (Eventually.of_forall fun n ↦ ?_)
  apply measure_mono_ae
  filter_upwards [(coeFn_le _ _).mpr (hle n), coeFn_abs (g n), coeFn_abs (f n)]
    with a ha hg hf
  change ε ≤ |g n a| → ε ≤ |f n a|
  rw [hg, hf] at ha
  exact fun hεg ↦ hεg.trans ha

/-- For a finite measure `μ`, if a sequence `(fₙ)` in `L¹(μ)` converges to zero
in measure, then `(|fₙ| ⊓ u)` converges to zero in `L¹(μ)` for every `u ≥ 0`
in `L¹(μ)`. -/
theorem tendsto_abs_inf_of_tendstoInMeasure [IsFiniteMeasure μ] {f : ℕ → Lp ℝ 1 μ}
    (hlim : TendstoInMeasure μ (fun n ↦ ⇑(f n)) atTop 0)
    {u : Lp ℝ 1 μ} (hu : 0 ≤ u) :
    Tendsto (fun n ↦ |f n| ⊓ u) atTop (𝓝 0) := by
  let v : ℕ → Lp ℝ 1 μ := fun n ↦ |f n| ⊓ u
  have hv (n) : 0 ≤ v n := le_inf (abs_nonneg _) hu
  have hui : UnifIntegrable (fun n ↦ ⇑(v n)) 1 μ := by
    refine (unifIntegrable_const (ι := ℕ) le_rfl (by norm_num) (Lp.memLp u)).ae_mono
      (fun n ↦ Lp.aestronglyMeasurable (v n)) fun n ↦ ?_
    filter_upwards [(coeFn_nonneg (v n)).mpr (hv n), (coeFn_nonneg u).mpr hu,
      (coeFn_le (v n) u).mpr inf_le_right] with a ha hb hab
    rw [Real.enorm_eq_ofReal ha, Real.enorm_eq_ofReal hb]
    exact ENNReal.ofReal_le_ofReal hab
  have hmeasure : TendstoInMeasure μ (fun n ↦ ⇑(v n)) atTop 0 :=
    tendstoInMeasure_zero_of_abs_le hlim fun n ↦ by
      rw [abs_of_nonneg (hv n)]
      exact inf_le_left
  have hnorm := tendsto_Lp_finite_of_tendstoInMeasure le_rfl (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
    (fun n ↦ Lp.aestronglyMeasurable (v n)) MemLp.zero hui hmeasure
  simpa only [MemLp.toLp_zero] using
    (tendsto_Lp_iff_tendsto_eLpNorm v (0 : α → ℝ) MemLp.zero).mpr hnorm

end MeasureTheory.Lp
