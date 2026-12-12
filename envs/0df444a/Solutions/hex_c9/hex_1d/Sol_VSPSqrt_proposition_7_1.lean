-- Prove2me | solution 1 for VSPSqrt.proposition_7_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T22:23:49.438897+00:00
-- url     : https://prove2.me/submissions/5f43b04c-4e9d-41ca-bd57-2142f8cd3371
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_79.hex_e8.Def_VSPSqrt_Bulk
import Theorems.hex_1c.hex_48.Thm_VSPSqrt_corollary_6_6

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

namespace VSPSqrt.Prop71Aux
open VSPSqrt

/-! ### Hölder with a distinguished factor -/

lemma holder_main {Ω ι : Type} [MeasurableSpace Ω] (P : Measure Ω) (s : Finset ι)
    (a : Ω → ℂ) (b : ι → Ω → ℂ) (ha : Measurable a) (hb : ∀ i ∈ s, Measurable (b i))
    (p : ℝ) (hp : 1 ≤ p) (r : ι → ℝ) (hr : ∀ i ∈ s, 0 < r i)
    (hsum : (p - 1) / p + ∑ i ∈ s, 1 / r i = 1) :
    ∫⁻ q, ‖a q‖ₑ ^ (p - 1) * ∏ i ∈ s, ‖b i q‖ₑ ∂P ≤
      eLpNorm a (ENNReal.ofReal p) P ^ (p - 1) *
        ∏ i ∈ s, eLpNorm (b i) (ENNReal.ofReal (r i)) P := by
  have hp0 : 0 < p := by linarith
  have h := ENNReal.lintegral_mul_prod_norm_pow_le (μ := P) s
    (g := fun q => ‖a q‖ₑ ^ p) (f := fun i q => ‖b i q‖ₑ ^ (r i))
    (ha.enorm.pow_const p).aemeasurable
    (fun i hi => ((hb i hi).enorm.pow_const _).aemeasurable)
    ((p - 1) / p) (p := fun i => 1 / r i) hsum (div_nonneg (by linarith) hp0.le)
    (fun i hi => (one_div_pos.mpr (hr i hi)).le)
  have hL : (fun q => (‖a q‖ₑ ^ p) ^ ((p - 1) / p) * ∏ i ∈ s, (‖b i q‖ₑ ^ (r i)) ^ (1 / r i)) =
      fun q => ‖a q‖ₑ ^ (p - 1) * ∏ i ∈ s, ‖b i q‖ₑ := by
    funext q
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp0.ne']
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (hr i hi).ne', ENNReal.rpow_one]
  rw [hL] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul]
    congr 1; field_simp
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr i hi) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (hr i hi).le]

/-! ### The dual function `ζ` -/

/-- `ζ = conj(a) |a|^{p-2} / M^{p-1}`. -/
noncomputable def zeta {Ω : Type} (a : Ω → ℂ) (p M : ℝ) (q : Ω) : ℂ :=
  (starRingEnd ℂ) (a q) * ((‖a q‖ ^ (p - 2) / M ^ (p - 1) : ℝ) : ℂ)

lemma measurable_zeta {Ω : Type} [MeasurableSpace Ω] {a : Ω → ℂ} (ha : Measurable a) (p M : ℝ) :
    Measurable (zeta a p M) := by
  unfold zeta
  refine (Complex.continuous_conj.measurable.comp ha).mul ?_
  exact Complex.measurable_ofReal.comp ((ha.norm.pow_const _).div_const _)

lemma norm_zeta_le {Ω : Type} (a : Ω → ℂ) (p M : ℝ) (hM : 0 < M) (q : Ω) :
    ‖zeta a p M q‖ ≤ ‖a q‖ ^ (p - 1) / M ^ (p - 1) := by
  unfold zeta
  have hMp : 0 < M ^ (p - 1) := Real.rpow_pos_of_pos hM _
  rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hMp.le)]
  rcases eq_or_lt_of_le (norm_nonneg (a q)) with h0 | hpos
  · rw [← h0, zero_mul]; exact div_nonneg (Real.rpow_nonneg le_rfl _) hMp.le
  · rw [← mul_div_assoc]
    apply le_of_eq; congr 1
    conv_lhs => arg 1; rw [← Real.rpow_one ‖a q‖]
    rw [← Real.rpow_add hpos]; ring_nf

lemma zeta_mul_self {Ω : Type} (a : Ω → ℂ) (p M : ℝ) (hp : 1 ≤ p) (q : Ω) :
    zeta a p M q * a q = ((‖a q‖ ^ p / M ^ (p - 1) : ℝ) : ℂ) := by
  unfold zeta
  rw [mul_comm, ← mul_assoc, mul_comm (a q), Complex.conj_mul']
  rcases eq_or_lt_of_le (norm_nonneg (a q)) with h0 | hpos
  · rw [← h0]; simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · push_cast
    rw [← mul_div_assoc]
    congr 1
    have : (‖a q‖ : ℂ) ^ 2 = ((‖a q‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
      rw [Real.rpow_two]; push_cast; rfl
    rw [this, ← Complex.ofReal_mul, ← Real.rpow_add hpos]
    ring_nf

lemma enorm_zeta_le {Ω : Type} (a : Ω → ℂ) (p M : ℝ) (hp : 1 ≤ p) (hM : 0 < M) (q : Ω) :
    ‖zeta a p M q‖ₑ ≤ (ENNReal.ofReal M ^ (p - 1))⁻¹ * ‖a q‖ₑ ^ (p - 1) := by
  have hMp : 0 < M ^ (p - 1) := Real.rpow_pos_of_pos hM _
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg hM.le (by linarith),
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
    ← ENNReal.ofReal_inv_of_pos hMp, ← ENNReal.ofReal_mul (inv_nonneg.mpr hMp.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_mul_eq_div]
  exact norm_zeta_le a p M hM q

/-- Hölder for `ζ`: `𝔼[|ζ| ∏ |b_i|] ≤ ∏ ‖b_i‖_{r_i}`. -/
lemma holder_zeta {Ω ι : Type} [MeasurableSpace Ω] (P : Measure Ω) (s : Finset ι)
    (a : Ω → ℂ) (b : ι → Ω → ℂ) (ha : Measurable a) (hb : ∀ i ∈ s, Measurable (b i))
    (p : ℝ) (hp : 1 ≤ p) (M : ℝ) (hM : 0 < M)
    (haM : eLpNorm a (ENNReal.ofReal p) P = ENNReal.ofReal M)
    (r : ι → ℝ) (hr : ∀ i ∈ s, 0 < r i)
    (hsum : (p - 1) / p + ∑ i ∈ s, 1 / r i = 1) :
    ∫⁻ q, ‖zeta a p M q‖ₑ * ∏ i ∈ s, ‖b i q‖ₑ ∂P ≤
        ∏ i ∈ s, eLpNorm (b i) (ENNReal.ofReal (r i)) P := by
  set C : ℝ≥0∞ := ENNReal.ofReal M ^ (p - 1)
  have hC0 : C ≠ 0 := by
    exact (ENNReal.rpow_pos (by simpa using hM) ENNReal.ofReal_ne_top).ne'
  have hCt : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  calc ∫⁻ q, ‖zeta a p M q‖ₑ * ∏ i ∈ s, ‖b i q‖ₑ ∂P
      ≤ ∫⁻ q, C⁻¹ * (‖a q‖ₑ ^ (p - 1) * ∏ i ∈ s, ‖b i q‖ₑ) ∂P := by
        refine lintegral_mono fun q => ?_
        rw [← mul_assoc]
        exact mul_le_mul_left (enorm_zeta_le a p M hp hM q) _
    _ = C⁻¹ * ∫⁻ q, ‖a q‖ₑ ^ (p - 1) * ∏ i ∈ s, ‖b i q‖ₑ ∂P :=
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hC0)
    _ ≤ C⁻¹ * (C * ∏ i ∈ s, eLpNorm (b i) (ENNReal.ofReal (r i)) P) := by
        gcongr
        have h := holder_main P s a b ha hb p hp r hr hsum
        rwa [haM] at h
    _ = ∏ i ∈ s, eLpNorm (b i) (ENNReal.ofReal (r i)) P := ENNReal.inv_mul_cancel_left hC0 hCt

/-- The single-function case: `𝔼[|ζ| |b|] ≤ ‖b‖_p`. -/
lemma holder_zeta_one {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (a b : Ω → ℂ) (ha : Measurable a) (hb : Measurable b)
    (p : ℝ) (hp : 1 ≤ p) (M : ℝ) (hM : 0 < M)
    (haM : eLpNorm a (ENNReal.ofReal p) P = ENNReal.ofReal M) :
    ∫⁻ q, ‖zeta a p M q‖ₑ * ‖b q‖ₑ ∂P ≤ eLpNorm b (ENNReal.ofReal p) P := by
  have h := holder_zeta P ({()} : Finset Unit) a (fun _ => b) ha (fun _ _ => hb) p hp M hM haM
    (fun _ => p) (fun _ _ => by linarith)
    (by rw [Finset.sum_singleton]; field_simp; ring)
  simpa using h


instance instProbGauss (N : ℕ) : IsProbabilityMeasure (gaussVec N) := by
  unfold gaussVec; infer_instance

/-- The bulk law `φ γ` is a probability measure. -/
lemma isProb_bulk (N : ℕ) (φ : Vec N → ℝ) (σ : ℝ) (hφ : IsBulkDensity N φ σ) :
    IsProbabilityMeasure ((gaussVec N).withDensity (fun x => ENNReal.ofReal (φ x))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable φ (gaussVec N) :=
    Integrable.of_integral_ne_zero (by rw [hφ.2.2.1]; norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hφ.2.1),
    hφ.2.2.1, ENNReal.ofReal_one]

/-- Real inequality `φ^α ≤ e^{σ(α-1)} φ` for `0 ≤ φ ≤ e^σ`, `α ≥ 1`. -/
lemma rpow_le_of_le_exp {x σ α : ℝ} (hx : 0 ≤ x) (hxσ : x ≤ Real.exp σ) (hα : 1 ≤ α) :
    x ^ α ≤ Real.exp (σ * (α - 1)) * x := by
  rcases eq_or_lt_of_le hx with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith)]; simp
  · have h1 : x ^ (α - 1) ≤ Real.exp σ ^ (α - 1) :=
      Real.rpow_le_rpow hx hxσ (by linarith)
    rw [← Real.exp_mul] at h1
    have h2 : x ^ α = x ^ (α - 1) * x := by
      rw [Real.rpow_sub_one hpos.ne']; field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 hx

/-- The change-of-density bound (eq:density): `‖g‖_{L^p(bulk)} ≤ e^{σ/s} ‖g‖_{L^s(γ ⊗ γ)}`. -/
lemma density_bound (N : ℕ) (φ : Vec N → ℝ) (σ : ℝ) (hφ : IsBulkDensity N φ σ)
    (g : Vec N × Vec N → ℂ) (hg : Measurable g) (p s : ℝ) (hp : 0 < p) (hps : p < s) :
    eLpNorm g (ENNReal.ofReal p) (bulkPair N φ) ≤
      ENNReal.ofReal (Real.exp (σ / s)) *
        eLpNorm g (ENNReal.ofReal s) ((gaussVec N).prod (gaussVec N)) := by
  set γ := gaussVec N with hγ
  set ψ : Vec N → ℝ≥0∞ := fun y => ENNReal.ofReal (φ y) with hψ
  have hψm : Measurable ψ := ENNReal.measurable_ofReal.comp hφ.1
  have hs : 0 < s := by linarith
  have hP : bulkPair N φ = (γ.prod γ).withDensity (fun z => ψ z.1) := by
    unfold bulkPair; exact prod_withDensity_left hψm
  set α : ℝ := s / (s - p) with hα
  set β : ℝ := s / p with hβ
  have hsp : 0 < s - p := by linarith
  have hα1 : 1 ≤ α := by rw [hα, le_div_iff₀ hsp]; linarith
  have hconj : α.HolderConjugate β := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [hα, lt_div_iff₀ hsp]; linarith, ?_⟩
    rw [hα, hβ, inv_div, inv_div]; field_simp; ring
  -- the integral of `ψ^α`
  have hψα : ∫⁻ y, ψ y ^ α ∂γ ≤ ENNReal.ofReal (Real.exp (σ * (α - 1))) := by
    have hint : Integrable φ γ :=
      Integrable.of_integral_ne_zero (by rw [hγ, hφ.2.2.1]; norm_num)
    have h1 : ∫⁻ y, ψ y ∂γ = 1 := by
      rw [hψ, ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hφ.2.1),
        hφ.2.2.1, ENNReal.ofReal_one]
    calc ∫⁻ y, ψ y ^ α ∂γ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (σ * (α - 1))) * ψ y ∂γ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hφ.2.2.2.1] with y hy
          rw [hψ]; simp only
          rw [ENNReal.ofReal_rpow_of_nonneg (hφ.2.1 y) (by linarith),
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal (rpow_le_of_le_exp (hφ.2.1 y) hy hα1)
      _ = ENNReal.ofReal (Real.exp (σ * (α - 1))) := by
          rw [lintegral_const_mul _ hψm, h1, mul_one]
  have hψα' : ∫⁻ z, (ψ z.1) ^ α ∂(γ.prod γ) ≤ ENNReal.ofReal (Real.exp (σ * (α - 1))) := by
    rw [(measurePreserving_fst (μ := γ) (ν := γ)).lintegral_comp (hψm.pow_const α)]
    exact hψα
  -- Hölder
  have hH : ∫⁻ z, ψ z.1 * ‖g z‖ₑ ^ p ∂(γ.prod γ) ≤
      (ENNReal.ofReal (Real.exp (σ * (α - 1)))) ^ (1 / α) *
        (∫⁻ z, ‖g z‖ₑ ^ s ∂(γ.prod γ)) ^ (1 / β) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (γ.prod γ) hconj
      (f := fun z => ψ z.1) (g := fun z => ‖g z‖ₑ ^ p)
      (hψm.comp measurable_fst).aemeasurable (hg.enorm.pow_const p).aemeasurable
    have hpow : (fun z => (‖g z‖ₑ ^ p) ^ β) = fun z => ‖g z‖ₑ ^ s := by
      funext z; rw [← ENNReal.rpow_mul, hβ, mul_div_cancel₀ _ hp.ne']
    simp only [Pi.mul_apply] at h
    rw [hpow] at h
    refine h.trans ?_
    gcongr
  have hpE : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hsE : ENNReal.ofReal s ≠ 0 := by simpa using hs
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpE ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hsE ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hs.le, hP]
  have hW : ∫⁻ z, ‖g z‖ₑ ^ p ∂((γ.prod γ).withDensity fun z => ψ z.1) =
      ∫⁻ z, ψ z.1 * ‖g z‖ₑ ^ p ∂(γ.prod γ) :=
    lintegral_withDensity_eq_lintegral_mul _ (hψm.comp measurable_fst) (hg.enorm.pow_const p)
  rw [hW]
  calc (∫⁻ z, ψ z.1 * ‖g z‖ₑ ^ p ∂(γ.prod γ)) ^ (1 / p)
      ≤ ((ENNReal.ofReal (Real.exp (σ * (α - 1)))) ^ (1 / α) *
        (∫⁻ z, ‖g z‖ₑ ^ s ∂(γ.prod γ)) ^ (1 / β)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hH (by positivity)
    _ = ENNReal.ofReal (Real.exp (σ / s)) * (∫⁻ z, ‖g z‖ₑ ^ s ∂(γ.prod γ)) ^ (1 / s) := by
        have e1 : σ * (α - 1) * (1 / α * (1 / p)) = σ / s := by rw [hα]; field_simp; ring
        have e2 : 1 / β * (1 / p) = 1 / s := by rw [hβ]; field_simp
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity),
          ← Real.exp_mul, e1, e2]

/-! ### Gaussian moments -/

lemma abs_rpow_le (x q : ℝ) (hq : 1 ≤ q) :
    |x| ^ q ≤ Real.sqrt q ^ q * (Real.exp (Real.sqrt q * x) + Real.exp (-(Real.sqrt q * x))) := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by linarith)
  set y := |x| / Real.sqrt q with hy
  have hy0 : 0 ≤ y := div_nonneg (abs_nonneg x) hsq.le
  have hxy : |x| = Real.sqrt q * y := by rw [hy]; field_simp
  have hye : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h1 : y ^ q ≤ Real.exp y ^ q := Real.rpow_le_rpow hy0 hye (by linarith)
  rw [← Real.exp_mul] at h1
  have h2 : y * q = Real.sqrt q * |x| := by
    rw [hxy, hy]; field_simp
    rw [Real.sq_sqrt (by linarith)]
  rw [h2] at h1
  have h3 : Real.exp (Real.sqrt q * |x|) ≤
      Real.exp (Real.sqrt q * x) + Real.exp (-(Real.sqrt q * x)) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(Real.sqrt q * x))]
    · rw [abs_of_nonpos hx]; rw [mul_neg]; linarith [Real.exp_pos (Real.sqrt q * x)]
  rw [hxy, Real.mul_rpow hsq.le hy0]
  exact mul_le_mul_of_nonneg_left (h1.trans h3) (Real.rpow_nonneg hsq.le _)

lemma lintegral_exp_gauss (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal (Real.exp (t ^ 2 / 2)) := by
  have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simp only [mgf, id, NNReal.coe_one, zero_mul, one_mul, zero_add] at hmgf
  have hint : Integrable (fun x => Real.exp (t * x)) (gaussianReal 0 1) :=
    Integrable.of_integral_ne_zero (by rw [hmgf]; exact (Real.exp_pos _).ne')
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le), hmgf]

lemma gauss_moment (q : ℝ) (hq : 1 ≤ q) :
    ∫⁻ x, ‖x‖ₑ ^ q ∂(gaussianReal 0 1) ≤ ENNReal.ofReal ((4 * Real.sqrt q) ^ q) := by
  have hsq : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  calc ∫⁻ x, ‖x‖ₑ ^ q ∂(gaussianReal 0 1)
      ≤ ∫⁻ x, ENNReal.ofReal (Real.sqrt q ^ q) * (ENNReal.ofReal (Real.exp (Real.sqrt q * x)) +
          ENNReal.ofReal (Real.exp ((-Real.sqrt q) * x))) ∂(gaussianReal 0 1) := by
        refine lintegral_mono fun x => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
          ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hsq _), Real.norm_eq_abs, neg_mul]
        exact ENNReal.ofReal_le_ofReal (abs_rpow_le x q hq)
    _ = ENNReal.ofReal (Real.sqrt q ^ q) * (ENNReal.ofReal (Real.exp (q / 2)) +
          ENNReal.ofReal (Real.exp (q / 2))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left
          (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (Real.sqrt q * x))),
          lintegral_exp_gauss, lintegral_exp_gauss, neg_sq, Real.sq_sqrt (by linarith)]
    _ ≤ ENNReal.ofReal ((4 * Real.sqrt q) ^ q) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hsq _)]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.mul_rpow (by norm_num) hsq, mul_comm (4 ^ q)]
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hsq _)
        have he : Real.exp (q / 2) ≤ 2 ^ q := by
          rw [show q / 2 = (1 / 2) * q by ring, Real.exp_mul]
          apply Real.rpow_le_rpow (Real.exp_pos _).le _ (by linarith)
          have : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
        have h2 : (2 : ℝ) ≤ 2 ^ q := by
          calc (2 : ℝ) = 2 ^ (1 : ℝ) := by norm_num
            _ ≤ 2 ^ q := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq
        have h4 : (4 : ℝ) ^ q = 2 ^ q * 2 ^ q := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        rw [h4]; nlinarith [Real.exp_pos (q / 2)]

/-- `‖⟨v, Z⟩‖_q ≤ 4 √q` for a unit vector `v` and `Z ∼ γ_N`. -/
lemma gauss_inner_unit (N : ℕ) (v : Vec N) (hv : ‖v‖ = 1) (q : ℝ) (hq : 1 ≤ q) :
    eLpNorm (fun z : Vec N => inner ℝ v z) (ENNReal.ofReal q) (gaussVec N) ≤
      ENNReal.ofReal (4 * Real.sqrt q) := by
  have hq0 : 0 < q := by linarith
  set L : StrongDual ℝ (Vec N) := innerSL ℝ v with hL
  have hmap : (gaussVec N).map L = gaussianReal 0 1 := by
    unfold gaussVec
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, hL, innerSL_apply_norm, hv]
    simp
  have hfun : (fun z : Vec N => inner ℝ v z) = (fun x : ℝ => x) ∘ L := by
    funext z; simp [hL]
  rw [hfun, ← eLpNorm_map_measure (by fun_prop) (by fun_prop), hmap,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le]
  calc (∫⁻ x, ‖x‖ₑ ^ q ∂(gaussianReal 0 1)) ^ (1 / q)
      ≤ (ENNReal.ofReal ((4 * Real.sqrt q) ^ q)) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (gauss_moment q hq) (by positivity)
    _ = ENNReal.ofReal (4 * Real.sqrt q) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul
          (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one]

/-- Scaling: a bound for unit vectors gives a bound for all vectors. -/
lemma inner_scale {N : ℕ} (P : Measure (Vec N)) (q C : ℝ) (_hC : 0 ≤ C)
    (h : ∀ v : Vec N, ‖v‖ = 1 →
      eLpNorm (fun z : Vec N => inner ℝ v z) (ENNReal.ofReal q) P ≤ ENNReal.ofReal C)
    (u : Vec N) :
    eLpNorm (fun z : Vec N => inner ℝ u z) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (C * ‖u‖) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    set v : Vec N := ‖u‖⁻¹ • u with hv
    have hv1 : ‖v‖ = 1 := by
      rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    have hfun : (fun z : Vec N => inner ℝ u z) = ‖u‖ • fun z : Vec N => inner ℝ v z := by
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, hv, inner_smul_left]
      simp [hn.ne']
    rw [hfun, eLpNorm_const_smul, mul_comm C, ENNReal.ofReal_mul hn.le, ← ofReal_norm,
      Real.norm_eq_abs, abs_of_pos hn]
    exact mul_le_mul_right (h v hv1) _

/-! ### Tensor algebra (as in the proof of Corollary 7.2) -/

section Tensor
variable {N r : ℕ}

/-- The coordinate `w_i = Y_i + i Z_i`. -/
noncomputable def w (q : Vec N × Vec N) (i : Fin N) : ℂ := (q.1 i : ℂ) + I * (q.2 i : ℂ)

lemma continuous_w (i : Fin N) : Continuous fun q : Vec N × Vec N => w q i := by
  unfold w
  have h1 : Continuous fun q : Vec N × Vec N => q.1 i :=
    ((PiLp.continuous_apply 2 _ i).comp continuous_fst)
  have h2 : Continuous fun q : Vec N × Vec N => q.2 i :=
    ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
  exact (continuous_ofReal.comp h1).add (continuous_const.mul (continuous_ofReal.comp h2))

/-- The monomial `∏_j w_{idx j}`. -/
noncomputable def mono (idx : Fin r → Fin N) (q : Vec N × Vec N) : ℂ := ∏ j, w q (idx j)

lemma continuous_mono (idx : Fin r → Fin N) : Continuous (mono idx) :=
  continuous_finsetProd _ fun j _ => continuous_w (idx j)

lemma cT_eq (T : (Fin r → Fin N) → ℂ) (q : Vec N × Vec N) :
    cTensorEval T q.1 q.2 = ∑ idx, T idx * mono idx q := rfl

lemma continuous_cT (T : (Fin r → Fin N) → ℂ) :
    Continuous fun q : Vec N × Vec N => cTensorEval T q.1 q.2 := by
  simp only [cT_eq]
  exact continuous_finsetSum _ fun idx _ => continuous_const.mul (continuous_mono idx)

lemma mono_eq_single (idx : Fin r → Fin N) :
    (fun q : Vec N × Vec N => cTensorEval (Pi.single idx (1 : ℂ) : (Fin r → Fin N) → ℂ) q.1 q.2)
      = mono idx := by
  funext q
  rw [cT_eq, Finset.sum_eq_single idx (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- The block evaluation `⟨z, w^{⊗ g}⟩` of a test tensor indexed by the slots of `g`. -/
noncomputable def blockEval (g : Finset (Fin r)) (z : ((a : g) → Fin N) → ℂ)
    (q : Vec N × Vec N) : ℂ :=
  ∑ β, z β * ∏ a : g, w q (β a)

lemma continuous_blockEval (g : Finset (Fin r)) (z : ((a : g) → Fin N) → ℂ) :
    Continuous (blockEval g z) :=
  continuous_finsetSum _ fun β _ =>
    continuous_const.mul (continuous_finsetProd _ fun a _ => continuous_w (β a))

/-- Re-indexing a block test tensor by `Fin |g|`. -/
noncomputable def reindex (g : Finset (Fin r)) (z : ((a : g) → Fin N) → ℂ) :
    (Fin g.card → Fin N) → ℂ :=
  fun γ => z (fun a => γ (g.equivFin a))

lemma blockEval_eq (g : Finset (Fin r)) (z : ((a : g) → Fin N) → ℂ) (q : Vec N × Vec N) :
    blockEval g z q = cTensorEval (reindex g z) q.1 q.2 := by
  set e := g.equivFin
  let E : (Fin g.card → Fin N) ≃ ((a : g) → Fin N) := e.symm.arrowCongr (Equiv.refl _)
  unfold blockEval cTensorEval reindex
  rw [← Equiv.sum_comp E]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hE : E γ = fun a => γ (e a) := by
    funext a; simp [E, Equiv.arrowCongr_apply]
  rw [hE]
  congr 1
  exact Equiv.prod_comp e (fun j => w q (γ j))

lemma reindex_norm (g : Finset (Fin r)) (z : ((a : g) → Fin N) → ℂ) :
    ∑ γ, ‖reindex g z γ‖ ^ 2 = ∑ β, ‖z β‖ ^ 2 := by
  set e := g.equivFin
  let E : (Fin g.card → Fin N) ≃ ((a : g) → Fin N) := e.symm.arrowCongr (Equiv.refl _)
  rw [← Equiv.sum_comp E]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hE : E γ = fun a => γ (e a) := by
    funext a; simp [E, Equiv.arrowCongr_apply]
  rw [hE]; rfl

lemma dep_congr {P : Finset (Finset (Fin r))} (B : (g : P) → ((g.1 : Finset (Fin r)) → Fin N))
    (g g' : P) (h : g = g') (a : g.1) (a' : g'.1) (ha : (a : Fin r) = a') : B g a = B g' a' := by
  subst h; congr; exact Subtype.ext ha

/-- The multilinear identity: pairing the monomials against `⊗_g y^g`. -/
lemma key_identity (J : Finpartition (Finset.univ : Finset (Fin r)))
    (y : (g : Finset (Fin r)) → ((a : g) → Fin N) → ℂ) (q : Vec N × Vec N) :
    ∑ idx : Fin r → Fin N, (∏ g ∈ J.parts, y g (fun a => idx a)) * mono idx q =
      ∏ g ∈ J.parts, blockEval g (y g) q := by
  classical
  set P := J.parts
  have hmono : ∀ idx : Fin r → Fin N, mono idx q = ∏ g ∈ P, ∏ a : g, w q (idx a) := by
    intro idx
    unfold mono
    have h1 : ∏ j, w q (idx j) = ∏ j ∈ P.biUnion id, w q (idx j) := by rw [J.biUnion_parts]
    rw [h1, Finset.prod_biUnion J.disjoint]
    refine Finset.prod_congr rfl fun g _ => ?_
    exact (Finset.prod_coe_sort g (fun j => w q (idx j))).symm
  have hL : ∀ idx : Fin r → Fin N, (∏ g ∈ P, y g (fun a => idx a)) * mono idx q =
      ∏ g : P, (y g.1 (fun a => idx a) * ∏ a : g.1, w q (idx a)) := by
    intro idx
    rw [hmono, ← Finset.prod_mul_distrib]
    exact (Finset.prod_coe_sort P (fun g => y g (fun a => idx a) * ∏ a : g, w q (idx a))).symm
  simp only [hL]
  rw [← Finset.prod_coe_sort P (fun g => blockEval g (y g) q)]
  unfold blockEval
  rw [Fintype.prod_sum (fun (g : P) (β : (a : g.1) → Fin N) => y g.1 β * ∏ a : g.1, w q (β a))]
  let res : (Fin r → Fin N) → ((g : P) → ((a : g.1) → Fin N)) := fun idx g a => idx a
  have hpart : ∀ j : Fin r, J.part j ∈ P := fun j => J.part_mem.2 (Finset.mem_univ j)
  have hself : ∀ j : Fin r, j ∈ J.part j := fun j => J.mem_part_self.2 (Finset.mem_univ j)
  have hbij : Function.Bijective res := by
    constructor
    · intro idx idx' h
      funext j
      have := congrFun (congrFun h ⟨J.part j, hpart j⟩) ⟨j, hself j⟩
      exact this
    · intro B
      refine ⟨fun j => B ⟨J.part j, hpart j⟩ ⟨j, hself j⟩, ?_⟩
      funext g a
      exact dep_congr B _ _ (Subtype.ext (J.part_eq_of_mem g.2 a.2)) _ _ rfl
  exact Fintype.sum_bijective res hbij _ _ fun idx => rfl

lemma enorm_finset_prod {ι : Type} (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  simp only [enorm_eq_nnnorm, nnnorm_prod, ENNReal.ofNNReal_finsetProd]

end Tensor

/-! ### The base case `k = 1` -/

lemma sg_inner (N : ℕ) (φ : Vec N → ℝ) (σ : ℝ) (hφ : IsBulkDensity N φ σ) (u : Vec N)
    (q : ℝ) (hq : 1 ≤ q) :
    eLpNorm (fun y : Vec N => inner ℝ u y) (ENNReal.ofReal q)
        ((gaussVec N).withDensity (fun x => ENNReal.ofReal (φ x))) ≤
      ENNReal.ofReal (B1 * Real.sqrt q * ‖u‖) :=
  inner_scale _ q _ (by unfold B1; positivity) (fun v hv => hφ.2.2.2.2 v hv q hq) u

lemma gauss_inner (N : ℕ) (u : Vec N) (q : ℝ) (hq : 1 ≤ q) :
    eLpNorm (fun y : Vec N => inner ℝ u y) (ENNReal.ofReal q) (gaussVec N) ≤
      ENNReal.ofReal (4 * Real.sqrt q * ‖u‖) :=
  inner_scale _ q _ (by positivity) (fun v hv => gauss_inner_unit N v hv q hq) u

lemma base_bound (N : ℕ) (φ : Vec N → ℝ) (σ : ℝ) (hφ : IsBulkDensity N φ σ)
    (x : (Fin 1 → Fin N) → ℂ) (hx : ∑ idx, ‖x idx‖ ^ 2 ≤ 1) (q : ℝ) (hq : 1 ≤ q) :
    eLpNorm (fun z : Vec N × Vec N => cTensorEval x z.1 z.2) (ENNReal.ofReal q) (bulkPair N φ) ≤
      ENNReal.ofReal (18 * Real.sqrt q) := by
  have := isProb_bulk N φ σ hφ
  set Pφ := (gaussVec N).withDensity (fun x => ENNReal.ofReal (φ x)) with hPφ
  set e : (Fin 1 → Fin N) ≃ Fin N := Equiv.funUnique (Fin 1) (Fin N)
  set x' : Fin N → ℂ := fun i => x (e.symm i) with hx'
  set u : Vec N := WithLp.toLp 2 (fun i => (x' i).re) with hu
  set v : Vec N := WithLp.toLp 2 (fun i => (x' i).im) with hv
  have hx'sum : ∑ i, ‖x' i‖ ^ 2 ≤ 1 := by
    rw [hx']; rw [← Equiv.sum_comp e.symm (fun idx => ‖x idx‖ ^ 2)] at hx; exact hx
  have hu1 : ‖u‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hx'sum
    show ‖(x' i).re‖ ^ 2 ≤ ‖x' i‖ ^ 2
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hv1 : ‖v‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hx'sum
    show ‖(x' i).im‖ ^ 2 ≤ ‖x' i‖ ^ 2
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have hinner : ∀ (t : Vec N) (y : Vec N), inner ℝ t y = ∑ i, t i * y i := by
    intro t y; simp [PiLp.inner_apply, mul_comm]
  -- the pointwise bound
  have hpt : ∀ z : Vec N × Vec N, ‖cTensorEval x z.1 z.2‖ ≤
      (‖inner ℝ u z.1‖ + ‖inner ℝ v z.2‖) + (‖inner ℝ u z.2‖ + ‖inner ℝ v z.1‖) := by
    intro z
    have hsum : cTensorEval x z.1 z.2 = ∑ i, x' i * ((z.1 i : ℂ) + I * (z.2 i : ℂ)) := by
      unfold cTensorEval
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hx', e]
    have hre : cTensorEval x z.1 z.2 =
        ((inner ℝ u z.1 - inner ℝ v z.2 : ℝ) : ℂ) + I * ((inner ℝ u z.2 + inner ℝ v z.1 : ℝ) : ℂ) := by
      have hterm : ∀ i, x' i * ((z.1 i : ℂ) + I * (z.2 i : ℂ)) =
          (((x' i).re * z.1 i - (x' i).im * z.2 i : ℝ) : ℂ) +
            I * (((x' i).re * z.2 i + (x' i).im * z.1 i : ℝ) : ℂ) := by
        intro i; apply Complex.ext <;> simp
      rw [hsum, Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum, hinner, hinner, hinner,
        hinner, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [hre]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
    gcongr
    · exact norm_sub_le _ _
    · exact norm_add_le _ _
  -- measurability
  have hm : ∀ t : Vec N, Continuous fun y : Vec N => inner ℝ t y :=
    fun t => continuous_const.inner continuous_id
  have hq0 : 0 < q := by linarith
  have hqE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using hq
  have hfst : ∀ t : Vec N, eLpNorm (fun z : Vec N × Vec N => ‖inner ℝ t z.1‖) (ENNReal.ofReal q)
      (bulkPair N φ) ≤ ENNReal.ofReal (B1 * Real.sqrt q * ‖t‖) := by
    intro t
    rw [eLpNorm_norm]
    have := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal q) (hm t).aestronglyMeasurable
      (measurePreserving_fst (μ := Pφ) (ν := gaussVec N))
    unfold bulkPair
    rw [show (fun z : Vec N × Vec N => inner ℝ t z.1) = (fun y : Vec N => inner ℝ t y) ∘ Prod.fst
      from rfl, this]
    exact sg_inner N φ σ hφ t q hq
  have hsnd : ∀ t : Vec N, eLpNorm (fun z : Vec N × Vec N => ‖inner ℝ t z.2‖) (ENNReal.ofReal q)
      (bulkPair N φ) ≤ ENNReal.ofReal (4 * Real.sqrt q * ‖t‖) := by
    intro t
    rw [eLpNorm_norm]
    have := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal q) (hm t).aestronglyMeasurable
      (measurePreserving_snd (μ := Pφ) (ν := gaussVec N))
    unfold bulkPair
    rw [show (fun z : Vec N × Vec N => inner ℝ t z.2) = (fun y : Vec N => inner ℝ t y) ∘ Prod.snd
      from rfl, this]
    exact gauss_inner N t q hq
  have hmf : ∀ t : Vec N, AEStronglyMeasurable (fun z : Vec N × Vec N => ‖inner ℝ t z.1‖)
      (bulkPair N φ) := fun t => ((hm t).comp continuous_fst).norm.aestronglyMeasurable
  have hms : ∀ t : Vec N, AEStronglyMeasurable (fun z : Vec N × Vec N => ‖inner ℝ t z.2‖)
      (bulkPair N φ) := fun t => ((hm t).comp continuous_snd).norm.aestronglyMeasurable
  calc eLpNorm (fun z : Vec N × Vec N => cTensorEval x z.1 z.2) (ENNReal.ofReal q) (bulkPair N φ)
      ≤ eLpNorm (fun z : Vec N × Vec N => (‖inner ℝ u z.1‖ + ‖inner ℝ v z.2‖) +
          (‖inner ℝ u z.2‖ + ‖inner ℝ v z.1‖)) (ENNReal.ofReal q) (bulkPair N φ) := by
        refine eLpNorm_mono fun z => (hpt z).trans (le_of_eq ?_)
        exact (Real.norm_of_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (add_nonneg (norm_nonneg _) (norm_nonneg _)))).symm
    _ ≤ (eLpNorm (fun z : Vec N × Vec N => ‖inner ℝ u z.1‖) (ENNReal.ofReal q) (bulkPair N φ) +
          eLpNorm (fun z : Vec N × Vec N => ‖inner ℝ v z.2‖) (ENNReal.ofReal q) (bulkPair N φ)) +
        (eLpNorm (fun z : Vec N × Vec N => ‖inner ℝ u z.2‖) (ENNReal.ofReal q) (bulkPair N φ) +
          eLpNorm (fun z : Vec N × Vec N => ‖inner ℝ v z.1‖) (ENNReal.ofReal q) (bulkPair N φ)) := by
        refine (eLpNorm_add_le ((hmf u).add (hms v)) ((hms u).add (hmf v)) hqE).trans ?_
        gcongr
        · exact eLpNorm_add_le (hmf u) (hms v) hqE
        · exact eLpNorm_add_le (hms u) (hmf v) hqE
    _ ≤ (ENNReal.ofReal (B1 * Real.sqrt q * ‖u‖) + ENNReal.ofReal (4 * Real.sqrt q * ‖v‖)) +
        (ENNReal.ofReal (4 * Real.sqrt q * ‖u‖) + ENNReal.ofReal (B1 * Real.sqrt q * ‖v‖)) := by
        gcongr
        · exact hfst u
        · exact hsnd v
        · exact hsnd u
        · exact hfst v
    _ ≤ ENNReal.ofReal (18 * Real.sqrt q) := by
        have hs0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
        have hB : B1 = 5 := rfl
        rw [hB]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [norm_nonneg u, norm_nonneg v, mul_le_mul_of_nonneg_left hu1 hs0,
          mul_le_mul_of_nonneg_left hv1 hs0]


/-! ### Arithmetic -/

lemma Rconst_eq : Rconst = 128 := by unfold Rconst B1; norm_num

lemma rpow_quarter {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ ((n : ℝ) / 4) = (x ^ ((1 : ℝ) / 4)) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; ring_nf

lemma rpow_half_q {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ ((n : ℝ) / 2) = (x ^ ((1 : ℝ) / 4)) ^ (2 * n) := by
  rw [← rpow_quarter hx]; push_cast; ring_nf

lemma rpow_onehalf_q {x : ℝ} (hx : 0 ≤ x) : x ^ ((1 : ℝ) / 2) = (x ^ ((1 : ℝ) / 4)) ^ 2 := by
  have := rpow_half_q hx 1; simpa using this

lemma rpow_pred_half_q {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 1 ≤ n) :
    x ^ (((n : ℝ) - 1) / 2) = (x ^ ((1 : ℝ) / 4)) ^ (2 * (n - 1)) := by
  rw [← rpow_half_q hx]; congr 2; rw [Nat.cast_sub hn]; simp

lemma quarter_pow4 {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

lemma nat_four_mul_le (K : ℕ) (hK : 1 ≤ K) : 4 * K ≤ 4 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith

lemma nat_four_sq_le (K : ℕ) (hK : 2 ≤ K) : 4 * K ^ 2 ≤ 5 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 4 * (n + 1) ^ 2 ≤ 5 * (4 * n ^ 2) := by nlinarith
    rw [pow_succ 5 n]; omega

lemma exp_bound : 8 * Real.exp 1 ≤ 22 := by
  have := Real.exp_one_lt_d9; linarith

lemma P1 (K : ℕ) (hK : 1 ≤ K) (E : ℝ) (hE0 : 0 ≤ E) (hE : E ≤ 22) :
    4 * (K : ℝ) * E ^ K ≤ 128 ^ K := by
  have h1 : (4 * K : ℝ) ≤ 4 ^ K := by exact_mod_cast nat_four_mul_le K hK
  calc 4 * (K : ℝ) * E ^ K ≤ 4 ^ K * 22 ^ K :=
        mul_le_mul h1 (pow_le_pow_left₀ hE0 hE K) (by positivity) (by positivity)
    _ = 88 ^ K := by rw [← mul_pow]; norm_num
    _ ≤ 128 ^ K := pow_le_pow_left₀ (by norm_num) (by norm_num) K

lemma P2 (K : ℕ) (hK : 2 ≤ K) (E : ℝ) (hE0 : 0 ≤ E) (hE : E ≤ 22) :
    4 * (K : ℝ) ^ 2 * E ^ K ≤ 128 ^ K := by
  have h1 : (4 * (K : ℝ) ^ 2) ≤ 5 ^ K := by exact_mod_cast nat_four_sq_le K hK
  calc 4 * (K : ℝ) ^ 2 * E ^ K ≤ 5 ^ K * 22 ^ K :=
        mul_le_mul h1 (pow_le_pow_left₀ hE0 hE K) (by positivity) (by positivity)
    _ = 110 ^ K := by rw [← mul_pow]; norm_num
    _ ≤ 128 ^ K := pow_le_pow_left₀ (by norm_num) (by norm_num) K

lemma quad_close {F T H : ℝ} (hF : 0 ≤ F) (hH : 0 ≤ H) (U : ℝ) (h : F ^ 2 ≤ U * F + T)
    (hU : 2 * U ≤ H) (hT : 4 * T ≤ H ^ 2) : F ≤ H := by
  by_contra hc
  push Not at hc
  nlinarith [mul_le_mul_of_nonneg_right hU hF, mul_pos (by linarith : 0 < F - H)
    (by linarith : 0 < F + H / 2)]

/-- The closing inequality for the main bound (`k = m + 2`). -/
lemma core_bound (m : ℕ) (a b c E F : ℝ) (hb1 : 1 ≤ b) (hb4 : b ^ 4 = (m + 2 : ℕ))
    (hc1 : 1 ≤ c) (hab : b ^ 2 ≤ a) (habc : b ^ 4 * c ≤ a ^ 2) (hE0 : 0 ≤ E) (hE : E ≤ 22)
    (hF : 0 ≤ F)
    (h : F ^ 2 ≤ E ^ (m + 2) * (b ^ (2 * (m + 2)) * ((a / b) ^ (m + 2) * F +
      b ^ (2 * (m + 1)) * ((a / b) ^ 2 * F + 128 ^ (m + 2) * (a ^ 2 * c) ^ (m + 2))))) :
    F ≤ 128 ^ (m + 2) * c * a ^ (2 * (m + 1)) := by
  set K := m + 2 with hK
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by nlinarith
  have hc0 : 0 < c := by linarith
  set T1 := E ^ K * b ^ K * a ^ K with hT1
  set T2 := E ^ K * b ^ (4 * m) * b ^ 4 * a ^ 2 with hT2
  set T3 := E ^ K * b ^ (4 * m) * b ^ 6 * 128 ^ K * (a ^ 2 * c) ^ K with hT3
  set H := 128 ^ K * c * a ^ (2 * (m + 1)) with hH
  have hexp : E ^ K * (b ^ (2 * K) * ((a / b) ^ K * F +
      b ^ (2 * (m + 1)) * ((a / b) ^ 2 * F + 128 ^ K * (a ^ 2 * c) ^ K))) =
      (T1 + T2) * F + T3 := by
    rw [hT1, hT2, hT3, div_pow, div_pow, hK]
    field_simp
    ring
  rw [hexp] at h
  have hbm : b ^ (2 * m) ≤ a ^ m := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hab m
  have hb4m : b ^ (4 * m) ≤ a ^ (2 * m) := by
    rw [pow_mul, pow_mul a]
    have h2 : (b ^ 2) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) hab 2
    exact pow_le_pow_left₀ (by positivity) (by rw [← pow_mul] at h2; exact h2) m
  have hb4mc : b ^ (4 * m) * c ^ m ≤ a ^ (2 * m) := by
    rw [pow_mul, pow_mul a, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) habc m
  have hP1 := P1 K (by omega) E hE0 hE
  have hP2 := P2 K (by omega) E hE0 hE
  have hKb : (K : ℝ) = b ^ 4 := hb4.symm
  rw [hKb] at hP1 hP2
  have hT1b : 4 * T1 ≤ H := by
    have hbK : b ^ K ≤ b ^ (2 * m) * b ^ 4 := by
      rw [← pow_add]; exact pow_le_pow_right₀ hb1 (by omega)
    calc 4 * T1 ≤ 4 * (E ^ K * (b ^ (2 * m) * b ^ 4) * a ^ K) := by
          rw [hT1]; gcongr
      _ = (4 * b ^ 4 * E ^ K) * b ^ (2 * m) * a ^ K := by ring
      _ ≤ 128 ^ K * a ^ m * a ^ K := by gcongr
      _ ≤ 128 ^ K * c * (a ^ m * a ^ K) := by
          have hX : 0 ≤ 128 ^ K * (a ^ m * a ^ K) := by positivity
          have := mul_le_mul_of_nonneg_left hc1 hX
          linarith
      _ = H := by rw [hH, ← pow_add, hK]; ring_nf
  have hT2b : 4 * T2 ≤ H := by
    calc 4 * T2 = (4 * b ^ 4 * E ^ K) * b ^ (4 * m) * a ^ 2 := by rw [hT2]; ring
      _ ≤ 128 ^ K * a ^ (2 * m) * a ^ 2 := by gcongr
      _ ≤ 128 ^ K * c * (a ^ (2 * m) * a ^ 2) := by
          have hX : 0 ≤ 128 ^ K * (a ^ (2 * m) * a ^ 2) := by positivity
          have := mul_le_mul_of_nonneg_left hc1 hX
          linarith
      _ = H := by rw [hH, ← pow_add]; ring_nf
  have hT3b : 4 * T3 ≤ H ^ 2 := by
    have hb6 : b ^ 6 ≤ b ^ 4 * b ^ 4 := by
      rw [← pow_add]; exact pow_le_pow_right₀ hb1 (by norm_num)
    calc 4 * T3 = 4 * (E ^ K * b ^ (4 * m) * b ^ 6 * 128 ^ K * (a ^ (2 * m) * a ^ 4 *
          (c ^ m * c ^ 2))) := by
          rw [hT3, mul_pow, ← pow_mul, hK]; ring
      _ ≤ 4 * (E ^ K * b ^ (4 * m) * (b ^ 4 * b ^ 4) * 128 ^ K * (a ^ (2 * m) * a ^ 4 *
          (c ^ m * c ^ 2))) := by gcongr
      _ = (4 * (b ^ 4) ^ 2 * E ^ K) * (b ^ (4 * m) * c ^ m) * 128 ^ K * a ^ (2 * m) * a ^ 4 *
          c ^ 2 := by ring
      _ ≤ 128 ^ K * a ^ (2 * m) * 128 ^ K * a ^ (2 * m) * a ^ 4 * c ^ 2 := by gcongr
      _ = H ^ 2 := by rw [hH, hK]; ring
  have hH0 : 0 ≤ H := by positivity
  refine quad_close hF hH0 (T1 + T2) h (by linarith) hT3b

/-- The closing inequality for the `L^1` bound (`k = m + 2`, `p = 1`). -/
lemma core_bound1 (m : ℕ) (a b E F : ℝ) (hb1 : 1 ≤ b) (hab : b ^ 2 ≤ a)
    (hE0 : 0 ≤ E) (hE : E ≤ 22) (hF : 0 ≤ F)
    (h : F ^ 2 ≤ E ^ (m + 2) * (b ^ (2 * (m + 2)) * ((a / b) ^ (m + 2) * F +
      b ^ (2 * (m + 1)) * ((a / b) ^ 2 * F + 128 ^ (m + 2) * (a ^ 2 * 1) ^ (m + 2))))) :
    F ≤ 128 ^ (m + 2) * b ^ (2 * (m + 2)) * a ^ (m + 2) := by
  set K := m + 2 with hK
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by nlinarith
  set T1 := E ^ K * b ^ K * a ^ K with hT1
  set T2 := E ^ K * b ^ (2 * K) * b ^ (2 * m) * a ^ 2 with hT2
  set T3 := E ^ K * b ^ (4 * m + 6) * 128 ^ K * a ^ (2 * K) with hT3
  set H := 128 ^ K * b ^ (2 * K) * a ^ K with hH
  have hexp : E ^ K * (b ^ (2 * K) * ((a / b) ^ K * F +
      b ^ (2 * (m + 1)) * ((a / b) ^ 2 * F + 128 ^ K * (a ^ 2 * 1) ^ K))) =
      (T1 + T2) * F + T3 := by
    rw [hT1, hT2, hT3, div_pow, div_pow, hK]
    field_simp
    ring
  rw [hexp] at h
  have hbm : b ^ (2 * m) ≤ a ^ m := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hab m
  have hE4 : 4 * E ^ K ≤ 128 ^ K := by
    have := P1 K (by omega) E hE0 hE
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    nlinarith [pow_nonneg hE0 K]
  have hbK1 : 1 ≤ b ^ K := one_le_pow₀ hb1
  have hT1b : 4 * T1 ≤ H := by
    calc 4 * T1 = (4 * E ^ K) * b ^ K * a ^ K := by rw [hT1]; ring
      _ ≤ 128 ^ K * b ^ K * a ^ K := by gcongr
      _ ≤ 128 ^ K * b ^ K * a ^ K * b ^ K := by
          have hX : 0 ≤ 128 ^ K * b ^ K * a ^ K := by positivity
          have := mul_le_mul_of_nonneg_left hbK1 hX
          linarith
      _ = H := by rw [hH]; ring
  have hT2b : 4 * T2 ≤ H := by
    calc 4 * T2 = (4 * E ^ K) * b ^ (2 * K) * b ^ (2 * m) * a ^ 2 := by rw [hT2]; ring
      _ ≤ 128 ^ K * b ^ (2 * K) * a ^ m * a ^ 2 := by gcongr
      _ = H := by rw [hH, hK]; ring
  have hT3b : 4 * T3 ≤ H ^ 2 := by
    have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb1
    calc 4 * T3 = (4 * E ^ K) * b ^ (4 * m + 6) * 128 ^ K * a ^ (2 * K) := by rw [hT3]; ring
      _ ≤ 128 ^ K * b ^ (4 * m + 6) * 128 ^ K * a ^ (2 * K) := by gcongr
      _ ≤ 128 ^ K * b ^ (4 * m + 6) * 128 ^ K * a ^ (2 * K) * b ^ 2 := by
          have hX : 0 ≤ 128 ^ K * b ^ (4 * m + 6) * 128 ^ K * a ^ (2 * K) := by positivity
          have := mul_le_mul_of_nonneg_left hb2 hX
          linarith
      _ = H ^ 2 := by rw [hH, hK]; ring
  have hH0 : 0 ≤ H := by positivity
  exact quad_close hF hH0 (T1 + T2) h (by linarith) hT3b


/-- `H_j = R^j (μ/j)^{1/2} Σ^{(j-1)/2}`. -/
noncomputable def Hf (σ μ : ℝ) (j : ℕ) : ℝ :=
  Rconst ^ j * (μ / j) ^ ((1 : ℝ) / 2) * (σ + 2 * μ ^ 2 + μ) ^ (((j : ℝ) - 1) / 2)

lemma Rconst_pos : 0 < Rconst := by rw [Rconst_eq]; norm_num

lemma Hf_nonneg (σ μ : ℝ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (j : ℕ) : 0 ≤ Hf σ μ j := by
  unfold Hf
  have := Rconst_pos
  positivity

lemma rpow_half_sqrt {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x ^ ((n : ℝ) / 2) = Real.sqrt x ^ n := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]; ring_nf

lemma multiblock_arith (k : ℕ) (μ σ : ℝ) (hσ : 0 ≤ σ) (hk : 1 ≤ k) (hkμ : (k : ℝ) ≤ μ)
    (P : Finset (Finset (Fin k))) (hsum : ∑ g ∈ P, g.card = k) (hpos : ∀ g ∈ P, 1 ≤ g.card) :
    ((σ + 2 * μ ^ 2 + μ) / k) ^ ((P.card : ℝ) / 2) * ∏ g ∈ P, Hf σ μ g.card ≤
      Rconst ^ k * ((σ + 2 * μ ^ 2 + μ) * (μ / k)) ^ ((k : ℝ) / 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hμ0 : 0 < μ := by linarith
  set Sg := σ + 2 * μ ^ 2 + μ with hSg
  have hSg0 : 0 ≤ Sg := by positivity
  set p := μ / k with hp
  have hp1 : 1 ≤ p := by rw [hp, le_div_iff₀ hk0]; linarith
  set S := Real.sqrt Sg with hS
  set t := Real.sqrt p with ht
  have ht1 : 1 ≤ t := by rw [ht]; exact Real.one_le_sqrt.mpr hp1
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  set l := P.card with hl
  have hlk : l ≤ k := by
    have := Finset.card_nsmul_le_sum P (fun g => g.card) 1 hpos
    simpa [hsum] using this
  have hR := Rconst_pos
  have hHf : ∀ g ∈ P, Hf σ μ g.card ≤ Rconst ^ g.card * (Real.sqrt μ * S ^ (g.card - 1)) := by
    intro g hg
    unfold Hf
    rw [← hSg, rpow_pred_half_q hSg0 _ (hpos g hg), ← Real.sqrt_eq_rpow, mul_assoc]
    have hS' : (Sg ^ ((1 : ℝ) / 4)) ^ (2 * (g.card - 1)) = S ^ (g.card - 1) := by
      rw [pow_mul, ← rpow_onehalf_q hSg0, ← Real.sqrt_eq_rpow]
    rw [hS']
    gcongr
    exact div_le_self hμ0.le (by exact_mod_cast hpos g hg)
  have hprod : ∏ g ∈ P, Hf σ μ g.card ≤
      Rconst ^ k * (Real.sqrt μ ^ l * ∏ g ∈ P, S ^ (g.card - 1)) := by
    refine (Finset.prod_le_prod (fun g _ => Hf_nonneg σ μ hσ hμ0.le _) hHf).trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum,
      Finset.prod_const]
  have hkey : Real.sqrt (Sg / k) ^ l * (Real.sqrt μ ^ l * ∏ g ∈ P, S ^ (g.card - 1)) =
      t ^ l * S ^ k := by
    have h1 : Real.sqrt (Sg / k) * Real.sqrt μ = S * t := by
      rw [hS, ht, ← Real.sqrt_mul (div_nonneg hSg0 hk0.le), ← Real.sqrt_mul hSg0, hp]
      congr 1; ring
    have h2 : S ^ l * ∏ g ∈ P, S ^ (g.card - 1) = S ^ k := by
      rw [hl, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      rw [Finset.prod_congr rfl (fun g hg => (by
        rw [← pow_succ']; congr 1; have := hpos g hg; omega : S * S ^ (g.card - 1) = S ^ g.card)),
        Finset.prod_pow_eq_pow_sum, hsum]
    calc Real.sqrt (Sg / k) ^ l * (Real.sqrt μ ^ l * ∏ g ∈ P, S ^ (g.card - 1))
        = (Real.sqrt (Sg / k) * Real.sqrt μ) ^ l * ∏ g ∈ P, S ^ (g.card - 1) := by
          rw [mul_pow]; ring
      _ = t ^ l * (S ^ l * ∏ g ∈ P, S ^ (g.card - 1)) := by rw [h1, mul_pow]; ring
      _ = t ^ l * S ^ k := by rw [h2]
  rw [rpow_half_sqrt (div_nonneg hSg0 hk0.le), rpow_half_sqrt (mul_nonneg hSg0 (by positivity)),
    Real.sqrt_mul hSg0]
  calc Real.sqrt (Sg / k) ^ l * ∏ g ∈ P, Hf σ μ g.card
      ≤ Real.sqrt (Sg / k) ^ l * (Rconst ^ k * (Real.sqrt μ ^ l * ∏ g ∈ P, S ^ (g.card - 1))) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = Rconst ^ k * (t ^ l * S ^ k) := by rw [← hkey]; ring
    _ ≤ Rconst ^ k * (t ^ k * S ^ k) := by gcongr
    _ = Rconst ^ k * (S * t) ^ k := by rw [mul_pow]; ring

/-- The common right-hand side of the quadratic inequality. -/
noncomputable def quadRHS (σ μ : ℝ) (k : ℕ) (F : ℝ) : ℝ :=
  Real.exp k * (8 ^ k * (k : ℝ) ^ ((k : ℝ) / 2) *
    (((σ + 2 * μ ^ 2 + μ) / k) ^ ((k : ℝ) / 4) * F + (k : ℝ) ^ (((k : ℝ) - 1) / 2) *
      (((σ + 2 * μ ^ 2 + μ) / k) ^ ((1 : ℝ) / 2) * F +
        Rconst ^ k * ((σ + 2 * μ ^ 2 + μ) * (μ / k)) ^ ((k : ℝ) / 2))))

/-- Rewriting the quadratic inequality with `a = Σ^{1/4}`, `b = k^{1/4}`, `c = p^{1/2}`. -/
lemma quadRHS_eq (σ μ : ℝ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (k : ℕ) (hk : 1 ≤ k) (F : ℝ) :
    quadRHS σ μ k F = (8 * Real.exp 1) ^ k *
      (((k : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 * k) *
        (((σ + 2 * μ ^ 2 + μ) ^ ((1 : ℝ) / 4) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ k * F +
          ((k : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 * (k - 1)) *
            (((σ + 2 * μ ^ 2 + μ) ^ ((1 : ℝ) / 4) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 * F +
              128 ^ k * (((σ + 2 * μ ^ 2 + μ) ^ ((1 : ℝ) / 4)) ^ 2 *
                ((μ / k) ^ ((1 : ℝ) / 4)) ^ 2) ^ k))) := by
  have hk0 : (0 : ℝ) ≤ k := by positivity
  set Sg := σ + 2 * μ ^ 2 + μ with hSg
  have hSg0 : 0 ≤ Sg := by positivity
  have hp0 : 0 ≤ μ / k := by positivity
  unfold quadRHS
  rw [← hSg, rpow_half_q hk0, rpow_quarter (div_nonneg hSg0 hk0),
    Real.div_rpow hSg0 hk0, rpow_pred_half_q hk0 _ hk, rpow_onehalf_q (div_nonneg hSg0 hk0),
    Real.div_rpow hSg0 hk0, rpow_half_q (mul_nonneg hSg0 hp0), Real.mul_rpow hSg0 hp0,
    Rconst_eq, ← Real.exp_one_pow, pow_mul, mul_pow (Sg ^ ((1 : ℝ) / 4))]
  ring

lemma close_main (k : ℕ) (hk : 2 ≤ k) (μ σ : ℝ) (hσ : 0 ≤ σ) (hkμ : (k : ℝ) ≤ μ) (F : ℝ)
    (hF : 0 ≤ F) (h : F ^ 2 ≤ quadRHS σ μ k F) :
    F ≤ Rconst ^ k * (μ / k) ^ ((1 : ℝ) / 2) * (σ + 2 * μ ^ 2 + μ) ^ (((k : ℝ) - 1) / 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hμ0 : 0 ≤ μ := by linarith
  rw [quadRHS_eq σ μ hσ hμ0 k (by omega)] at h
  set Sg := σ + 2 * μ ^ 2 + μ with hSg
  have hSg0 : 0 ≤ Sg := by positivity
  set p := μ / k with hp
  have hp1 : 1 ≤ p := by rw [hp, le_div_iff₀ hk0]; linarith
  have hp0 : 0 ≤ p := by linarith
  set a := Sg ^ ((1 : ℝ) / 4) with ha
  set b := (k : ℝ) ^ ((1 : ℝ) / 4) with hb
  set d := p ^ ((1 : ℝ) / 4) with hd
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hd1 : 1 ≤ d := Real.one_le_rpow hp1 (by norm_num)
  have hb1 : 1 ≤ b := Real.one_le_rpow hk1 (by norm_num)
  have ha4 : a ^ 4 = Sg := quarter_pow4 hSg0
  have hb4 : b ^ 4 = k := quarter_pow4 hk0.le
  have hd4 : d ^ 4 = p := quarter_pow4 hp0
  have hc1 : 1 ≤ d ^ 2 := one_le_pow₀ hd1
  have hab : b ^ 2 ≤ a := by
    refine (pow_le_pow_iff_left₀ (by positivity) ha0 (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    rw [ha4, ← pow_mul, show 2 * 4 = 4 * 2 by norm_num, pow_mul, hb4, hSg]
    nlinarith
  have habc : b ^ 4 * d ^ 2 ≤ a ^ 2 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp ?_
    have e1 : (b ^ 4 * d ^ 2) ^ 2 = (k : ℝ) * μ := by
      rw [mul_pow, hb4, ← pow_mul, hd4, hp]; field_simp
    have e2 : (a ^ 2) ^ 2 = Sg := by rw [← pow_mul, ha4]
    rw [e1, e2, hSg]
    nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega] at h
  have hb4' : b ^ 4 = ((m + 2 : ℕ) : ℝ) := hb4
  have := core_bound m a b (d ^ 2) (8 * Real.exp 1) F hb1 hb4' hc1 hab habc
    (by positivity) exp_bound hF h
  rw [rpow_onehalf_q hp0, rpow_pred_half_q hSg0 _ (by omega), Rconst_eq,
    show m + 2 - 1 = m + 1 by omega]
  calc F ≤ 128 ^ (m + 2) * d ^ 2 * a ^ (2 * (m + 1)) := this
    _ = _ := by ring

lemma close_one (k : ℕ) (hk : 2 ≤ k) (σ : ℝ) (hσ : 0 ≤ σ) (F : ℝ)
    (hF : 0 ≤ F) (h : F ^ 2 ≤ quadRHS σ k k F) :
    F ≤ Rconst ^ k * (k : ℝ) ^ ((k : ℝ) / 2) * (σ + 2 * (k : ℝ) ^ 2 + k) ^ ((k : ℝ) / 4) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  rw [quadRHS_eq σ k hσ hk0.le k (by omega), div_self hk0.ne', Real.one_rpow, one_pow,
    mul_one] at h
  set Sg := σ + 2 * (k : ℝ) ^ 2 + k with hSg
  have hSg0 : 0 ≤ Sg := by positivity
  set a := Sg ^ ((1 : ℝ) / 4) with ha
  set b := (k : ℝ) ^ ((1 : ℝ) / 4) with hb
  have ha0 : 0 ≤ a := by positivity
  have hb1 : 1 ≤ b := Real.one_le_rpow hk1 (by norm_num)
  have ha4 : a ^ 4 = Sg := quarter_pow4 hSg0
  have hb4 : b ^ 4 = k := quarter_pow4 hk0.le
  have hab : b ^ 2 ≤ a := by
    refine (pow_le_pow_iff_left₀ (by positivity) ha0 (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    rw [ha4, ← pow_mul, show 2 * 4 = 4 * 2 by norm_num, pow_mul, hb4, hSg]
    nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega] at h
  have h' : F ^ 2 ≤ (8 * Real.exp 1) ^ (m + 2) * (b ^ (2 * (m + 2)) * ((a / b) ^ (m + 2) * F +
      b ^ (2 * (m + 1)) * ((a / b) ^ 2 * F + 128 ^ (m + 2) * (a ^ 2 * 1) ^ (m + 2)))) := by
    simpa using h
  have := core_bound1 m a b (8 * Real.exp 1) F hb1 hab (by positivity) exp_bound hF h'
  rw [rpow_half_q hk0.le, rpow_quarter hSg0, Rconst_eq]
  exact this


/-! ### The induction step -/

lemma step (N : ℕ) (φ : Vec N → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (hφ : IsBulkDensity N φ σ)
    (μ : ℝ) (k : ℕ) (hk : 2 ≤ k) (hkμ : (k : ℝ) ≤ μ)
    (IH : ∀ j : ℕ, 1 ≤ j → j < k → theta N j φ (μ / j) ≤ ENNReal.ofReal (Hf σ μ j))
    (x : (Fin k → Fin N) → ℂ) (hx : ∑ idx, ‖x idx‖ ^ 2 ≤ 1) :
    ∃ F : ℝ, 0 ≤ F ∧
      eLpNorm (fun q : Vec N × Vec N => cTensorEval x q.1 q.2) (ENNReal.ofReal (μ / k))
        (bulkPair N φ) ≤ ENNReal.ofReal F ∧ F ^ 2 ≤ quadRHS σ μ k F := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hμ0 : 0 < μ := by linarith
  set Sg := σ + 2 * μ ^ 2 + μ with hSg
  have hSg0 : 0 < Sg := by positivity
  set p := μ / k with hp
  have hp1 : 1 ≤ p := by rw [hp, le_div_iff₀ hk0]; linarith
  set s := Sg / k with hs
  have hps : p < s := by
    rw [hp, hs]; apply div_lt_div_of_pos_right _ hk0; nlinarith
  have hs2 : 2 ≤ s := by rw [hs, le_div_iff₀ hk0]; nlinarith
  have hs0 : 0 < s := by linarith
  set P := bulkPair N φ with hP
  have := isProb_bulk N φ σ hφ
  have hPprob : IsProbabilityMeasure P := by rw [hP]; unfold bulkPair; infer_instance
  set D := Rconst ^ k * (Sg * p) ^ ((k : ℝ) / 2) with hD
  have hD0 : 0 ≤ D := by have := Rconst_pos; positivity
  -- finiteness of all moments
  have hfin : ∀ T : (Fin k → Fin N) → ℂ,
      eLpNorm (fun q : Vec N × Vec N => cTensorEval T q.1 q.2) (ENNReal.ofReal p) P < ⊤ := by
    intro T
    refine (density_bound N φ σ hφ _ (continuous_cT T).measurable p s (by linarith)
      hps).trans_lt ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((corollary_6_6 N k hk T s hs2).trans_lt ENNReal.ofReal_lt_top)
  set a : Vec N × Vec N → ℂ := fun q => cTensorEval x q.1 q.2 with ha
  have ham : Measurable a := (continuous_cT x).measurable
  by_cases h0 : eLpNorm a (ENNReal.ofReal p) P = 0
  · refine ⟨0, le_rfl, by rw [h0]; exact bot_le, ?_⟩
    unfold quadRHS
    have := Rconst_pos
    simp only [mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  set M := (eLpNorm a (ENNReal.ofReal p) P).toReal with hM
  have hMpos : 0 < M := ENNReal.toReal_pos h0 (hfin x).ne
  have haM : eLpNorm a (ENNReal.ofReal p) P = ENNReal.ofReal M :=
    (ENNReal.ofReal_toReal (hfin x).ne).symm
  set ζ := zeta a p M with hζ
  have hζm : Measurable ζ := measurable_zeta ham p M
  -- integrability
  have hint : ∀ idx : Fin k → Fin N, Integrable (fun q => ζ q * mono idx q) P := by
    intro idx
    refine ⟨(hζm.mul (continuous_mono idx).measurable).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [enorm_mul]
    refine (holder_zeta_one P a (mono idx) ham (continuous_mono idx).measurable p hp1 M hMpos
      haM).trans_lt ?_
    have := hfin (Pi.single idx 1)
    rwa [mono_eq_single] at this
  set A : (Fin k → Fin N) → ℂ := fun idx => ∫ q, ζ q * mono idx q ∂P with hA
  have hpair : ∀ c : (Fin k → Fin N) → ℂ,
      ∑ idx, c idx * A idx = ∫ q, ζ q * cTensorEval c q.1 q.2 ∂P := by
    intro c
    have hfun : (fun q => ζ q * cTensorEval c q.1 q.2) =
        fun q => ∑ idx, c idx * (ζ q * mono idx q) := by
      funext q; rw [cT_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun idx _ => by ring
    rw [hfun, integral_finsetSum _ (fun idx _ => (hint idx).const_mul _)]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [integral_const_mul]
  set F := Real.sqrt (∑ idx, ‖A idx‖ ^ 2) with hF
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have hA2 : 0 ≤ ∑ idx, ‖A idx‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  -- (i) `M ≤ F`
  have hMF : M ≤ F := by
    have h1 : ∑ idx, x idx * A idx = (M : ℂ) := by
      rw [hpair x]
      have hfun : (fun q => ζ q * cTensorEval x q.1 q.2) =
          fun q => ((‖a q‖ ^ p / M ^ (p - 1) : ℝ) : ℂ) := by
        funext q; exact zeta_mul_self a p M hp1 q
      rw [hfun, integral_complex_ofReal, integral_div]
      have hmem : MemLp a (ENNReal.ofReal p) P := ⟨ham.aestronglyMeasurable, hfin x⟩
      have hI : ∫ q, ‖a q‖ ^ p ∂P = M ^ p := by
        have h2 := hmem.eLpNorm_eq_integral_rpow_norm (by simpa using (by linarith : 0 < p))
          ENNReal.ofReal_ne_top
        rw [haM, ENNReal.toReal_ofReal (by linarith)] at h2
        have hI0 : 0 ≤ ∫ q, ‖a q‖ ^ p ∂P := integral_nonneg fun q => by positivity
        have h3 := (ENNReal.ofReal_eq_ofReal_iff hMpos.le (by positivity)).mp h2
        rw [h3, ← Real.rpow_mul hI0, inv_mul_cancel₀ (by linarith), Real.rpow_one]
      rw [hI]
      congr 1
      rw [Real.rpow_sub_one hMpos.ne']
      have : M ^ p ≠ 0 := (Real.rpow_pos_of_pos hMpos p).ne'
      field_simp
    have h2 : M ≤ ∑ idx, ‖x idx‖ * ‖A idx‖ := by
      calc M = ‖(M : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hMpos.le]
        _ = ‖∑ idx, x idx * A idx‖ := by rw [h1]
        _ ≤ ∑ idx, ‖x idx * A idx‖ := norm_sum_le _ _
        _ = ∑ idx, ‖x idx‖ * ‖A idx‖ := by simp_rw [norm_mul]
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun idx => ‖x idx‖)
      (fun idx => ‖A idx‖)
    rw [hF, show M = Real.sqrt (M ^ 2) from (Real.sqrt_sq hMpos.le).symm]
    apply Real.sqrt_le_sqrt
    have h4 : M ^ 2 ≤ (∑ idx, ‖x idx‖ * ‖A idx‖) ^ 2 := pow_le_pow_left₀ hMpos.le h2 2
    nlinarith
  -- (ii) `F² ≤ e^{σ/s} Λ_s(Ā)`
  set Ab : (Fin k → Fin N) → ℂ := fun idx => (starRingEnd ℂ) (A idx) with hAb
  have hF2 : ((F ^ 2 : ℝ) : ℂ) = ∫ q, ζ q * cTensorEval Ab q.1 q.2 ∂P := by
    rw [← hpair Ab, hF, Real.sq_sqrt hA2]
    push_cast
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [hAb]; simp only; rw [Complex.conj_mul']
  have hamb : Measurable fun q : Vec N × Vec N => cTensorEval Ab q.1 q.2 :=
    (continuous_cT Ab).measurable
  have hF2le : ENNReal.ofReal (F ^ 2) ≤ ENNReal.ofReal (Real.exp (σ / s)) *
      eLpNorm (fun q : Vec N × Vec N => cTensorEval Ab q.1 q.2) (ENNReal.ofReal s)
        ((gaussVec N).prod (gaussVec N)) := by
    calc ENNReal.ofReal (F ^ 2) = ‖∫ q, ζ q * cTensorEval Ab q.1 q.2 ∂P‖ₑ := by
          rw [← hF2, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ ∫⁻ q, ‖ζ q * cTensorEval Ab q.1 q.2‖ₑ ∂P :=
          enorm_integral_le_lintegral_enorm (μ := P) (fun q => ζ q * cTensorEval Ab q.1 q.2)
      _ = ∫⁻ q, ‖ζ q‖ₑ * ‖cTensorEval Ab q.1 q.2‖ₑ ∂P := by simp_rw [enorm_mul]
      _ ≤ eLpNorm (fun q => cTensorEval Ab q.1 q.2) (ENNReal.ofReal p) P :=
          holder_zeta_one P a _ ham hamb p hp1 M hMpos haM
      _ ≤ _ := density_bound N φ σ hφ _ hamb p s (by linarith) hps
  -- (iii) partition norms of `Ā`
  have hhs : hsNorm (Ab : Tensor ℂ k (fun _ => N)) = F := by
    unfold hsNorm; rw [hF]; congr 1
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [hAb]; simp only [Complex.norm_conj]
  have hconj : ∀ (J : Finset (Finset (Fin k)))
      (y : (g : Finset (Fin k)) → ((a : g) → Fin N) → ℂ),
      ‖∑ idx, Ab idx * ∏ g ∈ J, y g (fun a => idx a)‖ =
        ‖∑ idx, A idx * ∏ g ∈ J, (starRingEnd ℂ) (y g (fun a => idx a))‖ := by
    intro J y
    rw [← Complex.norm_conj (∑ idx, A idx * _)]
    congr 1
    simp [map_sum, map_mul, map_prod, hAb]
  have hone : ∀ Q : Finpartition (Finset.univ : Finset (Fin k)), Q.parts.card = 1 →
      partNorm (Ab : Tensor ℂ k (fun _ => N)) Q.parts ≤ F := by
    intro Q hQ
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hQ
    have hguniv : g = Finset.univ := by
      have := Q.sup_parts; rw [hg, Finset.sup_singleton] at this; exact this
    unfold partNorm
    refine Real.sSup_le ?_ hF0
    rintro t ⟨y, hy, rfl⟩
    have hyg := hy g (by rw [hg]; exact Finset.mem_singleton_self g)
    rw [hg]
    simp only [Finset.prod_singleton]
    subst hguniv
    let res : (Fin k → Fin N) → ((a : (Finset.univ : Finset (Fin k))) → Fin N) :=
      fun idx a => idx a
    have hbij : Function.Bijective res := by
      constructor
      · intro i j h; funext l; exact congrFun h ⟨l, Finset.mem_univ l⟩
      · intro β; exact ⟨fun l => β ⟨l, Finset.mem_univ l⟩, rfl⟩
    have hsumy : ∑ idx, ‖y Finset.univ (res idx)‖ ^ 2 = ∑ β, ‖y Finset.univ β‖ ^ 2 :=
      Fintype.sum_bijective res hbij _ _ (fun idx => rfl)
    have hAb2 : ∑ idx, ‖Ab idx‖ ^ 2 = F ^ 2 := by
      rw [hF, Real.sq_sqrt hA2]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [hAb]; simp only [Complex.norm_conj]
    set X := ∑ idx, ‖Ab idx‖ * ‖y Finset.univ (res idx)‖ with hX
    have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => by positivity
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun idx => ‖Ab idx‖)
      (fun idx => ‖y Finset.univ (res idx)‖)
    have hXF : X ≤ F := by
      refine (pow_le_pow_iff_left₀ hX0 hF0 (by norm_num : (2 : ℕ) ≠ 0)).mp ?_
      have hy0 : 0 ≤ ∑ β, ‖y Finset.univ β‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
      rw [hX]
      calc (∑ idx, ‖Ab idx‖ * ‖y Finset.univ (res idx)‖) ^ 2
          ≤ (∑ idx, ‖Ab idx‖ ^ 2) * ∑ idx, ‖y Finset.univ (res idx)‖ ^ 2 := h3
        _ ≤ F ^ 2 * 1 := by
            rw [hAb2, hsumy]; exact mul_le_mul_of_nonneg_left hyg (by positivity)
        _ = F ^ 2 := mul_one _
    calc ‖∑ idx, Ab idx * y Finset.univ (fun a => idx a)‖
        ≤ ∑ idx, ‖Ab idx * y Finset.univ (fun a => idx a)‖ := norm_sum_le _ _
      _ = X := by rw [hX]; simp_rw [norm_mul]; rfl
      _ ≤ F := hXF
  have hmulti : ∀ Q : Finpartition (Finset.univ : Finset (Fin k)), 2 ≤ Q.parts.card →
      partNorm (Ab : Tensor ℂ k (fun _ => N)) Q.parts ≤ ∏ g ∈ Q.parts, Hf σ μ g.card := by
    intro Q hQ
    have hcard_pos : ∀ g ∈ Q.parts, 1 ≤ g.card := fun g hg =>
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Q.ne_bot hg))
    have hsum_card : ∑ g ∈ Q.parts, g.card = k := by rw [Q.sum_card_parts]; simp
    have hcard_lt : ∀ g ∈ Q.parts, g.card < k := by
      intro g hg
      obtain ⟨g', hg', hne⟩ := Finset.exists_mem_ne hQ g
      have hsub : ({g, g'} : Finset (Finset (Fin k))) ⊆ Q.parts := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have h1 := Finset.sum_le_sum_of_subset (f := fun g : Finset (Fin k) => g.card) hsub
      rw [Finset.sum_pair (Ne.symm hne), hsum_card] at h1
      have := hcard_pos g' hg'
      omega
    have hB0 : 0 ≤ ∏ g ∈ Q.parts, Hf σ μ g.card :=
      Finset.prod_nonneg fun g _ => Hf_nonneg σ μ hσ hμ0.le _
    unfold partNorm
    refine Real.sSup_le ?_ hB0
    rintro t ⟨y, hy, rfl⟩
    rw [hconj]
    set y' : (g : Finset (Fin k)) → ((a : g) → Fin N) → ℂ :=
      fun g β => (starRingEnd ℂ) (y g β) with hy'
    have hy'n : ∀ g ∈ Q.parts, ∑ i, ‖y' g i‖ ^ 2 ≤ 1 := fun g hg => by
      simpa [hy', Complex.norm_conj] using hy g hg
    have hpairQ : ∑ idx, A idx * ∏ g ∈ Q.parts, y' g (fun a => idx a) =
        ∫ q, ζ q * ∏ g ∈ Q.parts, blockEval g (y' g) q ∂P := by
      rw [show (∑ idx, A idx * ∏ g ∈ Q.parts, y' g (fun a => idx a)) =
          ∑ idx, (∏ g ∈ Q.parts, y' g (fun a => idx a)) * A idx from
        Finset.sum_congr rfl fun _ _ => mul_comm _ _]
      rw [hpair (fun idx => ∏ g ∈ Q.parts, y' g (fun a => idx a))]
      congr 1; funext q; congr 1
      rw [cT_eq]; exact key_identity Q y' q
    change ‖∑ idx, A idx * ∏ g ∈ Q.parts, y' g (fun a => idx a)‖ ≤ _
    rw [hpairQ]
    have hexp : (p - 1) / p + ∑ g ∈ Q.parts, 1 / (μ / (g.card : ℝ)) = 1 := by
      have : ∑ g ∈ Q.parts, 1 / (μ / (g.card : ℝ)) = (k : ℝ) / μ := by
        simp_rw [one_div_div]; rw [← Finset.sum_div]; congr 1; exact_mod_cast hsum_card
      rw [this, hp]; field_simp; ring
    have hH := holder_zeta P Q.parts a (fun g => blockEval g (y' g)) ham
      (fun g _ => (continuous_blockEval g (y' g)).measurable) p hp1 M hMpos haM
      (fun g => μ / (g.card : ℝ)) (fun g hg => div_pos hμ0 (by exact_mod_cast hcard_pos g hg))
      hexp
    have hblock : ∀ g ∈ Q.parts, eLpNorm (blockEval g (y' g))
        (ENNReal.ofReal (μ / (g.card : ℝ))) P ≤ ENNReal.ofReal (Hf σ μ g.card) := by
      intro g hg
      have hθ := IH g.card (hcard_pos g hg) (hcard_lt g hg)
      have hx' : ∑ i, ‖reindex g (y' g) i‖ ^ 2 ≤ 1 := by rw [reindex_norm]; exact hy'n g hg
      have hle := (le_iSup₂ (f := fun (x : (Fin g.card → Fin N) → ℂ)
        (_ : ∑ idx, ‖x idx‖ ^ 2 ≤ 1) =>
        eLpNorm (fun q : Vec N × Vec N => cTensorEval x q.1 q.2)
          (ENNReal.ofReal (μ / (g.card : ℝ))) (bulkPair N φ)) _ hx').trans hθ
      have hfe : blockEval g (y' g) =
          fun q : Vec N × Vec N => cTensorEval (reindex g (y' g)) q.1 q.2 := by
        funext q; exact blockEval_eq g (y' g) q
      rw [hfe]; exact hle
    have htot : ‖∫ q, ζ q * ∏ g ∈ Q.parts, blockEval g (y' g) q ∂P‖ₑ ≤
        ENNReal.ofReal (∏ g ∈ Q.parts, Hf σ μ g.card) := by
      refine (enorm_integral_le_lintegral_enorm (μ := P)
        (fun q => ζ q * ∏ g ∈ Q.parts, blockEval g (y' g) q)).trans ?_
      simp only [enorm_mul, enorm_finset_prod]
      refine hH.trans ?_
      rw [ENNReal.ofReal_prod_of_nonneg (fun g _ => Hf_nonneg σ μ hσ hμ0.le _)]
      exact Finset.prod_le_prod' hblock
    rw [← ofReal_norm] at htot
    exact (ENNReal.ofReal_le_ofReal_iff hB0).mp htot
  have hunivne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmax : maxPartTerm (Ab : Tensor ℂ k (fun _ => N)) s ≤ s ^ ((1 : ℝ) / 2) * F + D := by
    unfold maxPartTerm
    have : Nonempty (Finpartition (Finset.univ : Finset (Fin k))) :=
      ⟨Finpartition.indiscrete hunivne.ne_empty⟩
    refine ciSup_le fun Q => ?_
    have hne : Q.parts.Nonempty := Q.parts_nonempty hunivne.ne_empty
    have hc1 : 1 ≤ Q.parts.card := Finset.card_pos.mpr hne
    rcases Nat.lt_or_ge Q.parts.card 2 with hlt | hge
    · have hQ1 : Q.parts.card = 1 := by omega
      rw [hQ1, Nat.cast_one]
      calc s ^ ((1 : ℝ) / 2) * partNorm (Ab : Tensor ℂ k (fun _ => N)) Q.parts
          ≤ s ^ ((1 : ℝ) / 2) * F := mul_le_mul_of_nonneg_left (hone Q hQ1) (by positivity)
        _ ≤ _ := le_add_of_nonneg_right hD0
    · have hcard_pos : ∀ g ∈ Q.parts, 1 ≤ g.card := fun g hg =>
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Q.ne_bot hg))
      have hsum_card : ∑ g ∈ Q.parts, g.card = k := by rw [Q.sum_card_parts]; simp
      calc s ^ ((Q.parts.card : ℝ) / 2) * partNorm (Ab : Tensor ℂ k (fun _ => N)) Q.parts
          ≤ s ^ ((Q.parts.card : ℝ) / 2) * ∏ g ∈ Q.parts, Hf σ μ g.card :=
            mul_le_mul_of_nonneg_left (hmulti Q hge) (by positivity)
        _ ≤ D := multiblock_arith k μ σ hσ (by omega) hkμ Q.parts hsum_card hcard_pos
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  -- conclusion
  refine ⟨F, hF0, haM.le.trans (ENNReal.ofReal_le_ofReal hMF), ?_⟩
  set G := 8 ^ k * (k : ℝ) ^ ((k : ℝ) / 2) *
    (s ^ ((k : ℝ) / 4) * F + (k : ℝ) ^ (((k : ℝ) - 1) / 2) * (s ^ ((1 : ℝ) / 2) * F + D))
    with hG
  have hG0 : 0 ≤ G := by positivity
  have hC : eLpNorm (fun q : Vec N × Vec N => cTensorEval Ab q.1 q.2) (ENNReal.ofReal s)
      ((gaussVec N).prod (gaussVec N)) ≤ ENNReal.ofReal G := by
    refine (corollary_6_6 N k hk Ab s hs2).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hhs, hG]
    gcongr
  have h1 := hF2le.trans (mul_le_mul_right hC _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hexp : Real.exp (σ / s) ≤ Real.exp k := by
    apply Real.exp_le_exp.mpr
    rw [hs, div_div_eq_mul_div, div_le_iff₀ hSg0]
    nlinarith
  calc F ^ 2 ≤ Real.exp (σ / s) * G := h2
    _ ≤ Real.exp k * G := mul_le_mul_of_nonneg_right hexp hG0
    _ = quadRHS σ μ k F := by rw [hG]; unfold quadRHS; ring

/-! ### Assembly -/

lemma part1 (N : ℕ) (φ : Vec N → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (hφ : IsBulkDensity N φ σ)
    (μ : ℝ) (hμ : 1 ≤ μ) :
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ μ → theta N k φ (μ / k) ≤ ENNReal.ofReal (Hf σ μ k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk hkμ
  rcases Nat.lt_or_ge k 2 with hlt | hge
  · obtain rfl : k = 1 := by omega
    refine iSup₂_le fun x hx => ?_
    refine (base_bound N φ σ hφ x hx (μ / (1 : ℕ)) (by simpa using hμ)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    unfold Hf
    simp only [Nat.cast_one, div_one, pow_one, sub_self, zero_div, Real.rpow_zero, mul_one]
    rw [Rconst_eq, Real.sqrt_eq_rpow]
    have : 0 ≤ μ ^ ((1 : ℝ) / 2) := by positivity
    linarith
  · refine iSup₂_le fun x hx => ?_
    obtain ⟨F, hF0, hle, hq⟩ := step N φ σ hσ hφ μ k hge hkμ
      (fun j hj1 hjk => ih j hjk hj1 (by
        have : (j : ℝ) ≤ k := by exact_mod_cast hjk.le
        linarith)) x hx
    exact hle.trans (ENNReal.ofReal_le_ofReal (close_main k hge μ σ hσ hkμ F hF0 hq))

lemma part2 (N : ℕ) (φ : Vec N → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (hφ : IsBulkDensity N φ σ)
    (k : ℕ) (hk : 1 ≤ k) :
    theta N k φ 1 ≤
      ENNReal.ofReal (Rconst ^ k * (k : ℝ) ^ ((k : ℝ) / 2) *
        (σ + 2 * (k : ℝ) ^ 2 + k) ^ ((k : ℝ) / 4)) := by
  rcases Nat.lt_or_ge k 2 with hlt | hge
  · obtain rfl : k = 1 := by omega
    refine iSup₂_le fun x hx => ?_
    refine (base_bound N φ σ hφ x hx 1 le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Real.sqrt_one, mul_one, Nat.cast_one, pow_one, Real.one_rpow, one_pow]
    rw [Rconst_eq]
    have : 1 ≤ (σ + 2 + 1) ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h1 := part1 N φ σ hσ hφ k (by exact_mod_cast hk)
    refine iSup₂_le fun x hx => ?_
    obtain ⟨F, hF0, hle, hq⟩ := step N φ σ hσ hφ k k hge le_rfl
      (fun j hj1 hjk => h1 j hj1 (by exact_mod_cast hjk.le)) x hx
    rw [div_self hk0.ne'] at hle
    exact hle.trans (ENNReal.ofReal_le_ofReal (close_one k hge σ hσ F hF0 hq))

end VSPSqrt.Prop71Aux

open VSPSqrt VSPSqrt.Prop71Aux in
theorem solution (N : ℕ) (φ : Vec N → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hφ : IsBulkDensity N φ σ) :
    (∀ μ : ℝ, 1 ≤ μ → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ μ →
      theta N k φ (μ / k) ≤
        ENNReal.ofReal (Rconst ^ k * (μ / k) ^ ((1 : ℝ) / 2) *
          (σ + 2 * μ ^ 2 + μ) ^ (((k : ℝ) - 1) / 2))) ∧
    ∀ k : ℕ, 1 ≤ k →
      theta N k φ 1 ≤
        ENNReal.ofReal (Rconst ^ k * (k : ℝ) ^ ((k : ℝ) / 2) *
          (σ + 2 * (k : ℝ) ^ 2 + k) ^ ((k : ℝ) / 4)) :=
  ⟨fun μ hμ k hk hkμ => part1 N φ σ hσ hφ μ hμ k hk hkμ, fun k hk => part2 N φ σ hσ hφ k hk⟩
