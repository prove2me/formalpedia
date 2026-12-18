-- Prove2me | solution 1 for RegChannelRenyi.lemma_3_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:59:00.629417+00:00
-- url     : https://prove2.me/submissions/3c0b0c34-5fe0-4f56-b09d-de559a3b494a

import Mathlib
import Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational
import Theorems.hex_5c.hex_c8.Thm_Kyprianou_Ch01_stableAlphaOneSincSquaredIntegralValue
import Theorems.hex_05.hex_0d.Thm_Kyprianou_Ch01_stableAlphaOneCosineEqualsSincSquare

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology MeasureTheory

noncomputable section

open RegChannelRenyi

namespace L314

/-! ### Part A: the Fejér kernel -/

/-- `h_a(t) = (1 - cos(a t)) / t²` -/
def hk (a t : ℝ) : ℝ := (1 - Real.cos (a * t)) / t ^ 2

lemma hk_nonneg (a t : ℝ) : 0 ≤ hk a t := by
  unfold hk
  apply div_nonneg
  · linarith [Real.cos_le_one (a * t)]
  · positivity

lemma hk_bound (a t : ℝ) : hk a t ≤ (a ^ 2 / 2 + 2) * (1 + t ^ 2)⁻¹ := by
  unfold hk
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [mul_zero, Real.cos_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero]
    positivity
  · have ht2 : 0 < t ^ 2 := by positivity
    have h1 : 1 - Real.cos (a * t) ≤ (a * t) ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := a * t)]
    have h2 : 1 - Real.cos (a * t) ≤ 2 := by linarith [Real.neg_one_le_cos (a * t)]
    rw [← div_eq_mul_inv, div_le_div_iff₀ ht2 (by positivity)]
    nlinarith

lemma hk_measurable (a : ℝ) : Measurable (hk a) := by
  unfold hk
  fun_prop

lemma hk_integrable (a : ℝ) : Integrable (hk a) := by
  refine (integrable_inv_one_add_sq.const_mul (a ^ 2 / 2 + 2)).mono'
    (hk_measurable a).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hk_nonneg a t)]
  exact hk_bound a t

lemma int_one_sub_cos : ∫ x in Set.Ioi (0 : ℝ), (1 - Real.cos x) / x ^ 2 = Real.pi / 2 := by
  rw [Kyprianou.Ch01.stableAlphaOneCosineEqualsSincSquare,
    Kyprianou.Ch01.stableAlphaOneSincSquaredIntegralValue]

lemma hk_integral_Ioi_pos (b : ℝ) (hb : 0 < b) :
    ∫ x in Set.Ioi (0 : ℝ), hk b x = b * (Real.pi / 2) := by
  have h1 : ∀ x : ℝ, hk b x = b ^ 2 * ((1 - Real.cos (b * x)) / (b * x) ^ 2) := by
    intro x
    unfold hk
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · field_simp
  simp_rw [h1]
  rw [integral_const_mul,
    integral_comp_mul_left_Ioi (fun u => (1 - Real.cos u) / u ^ 2) 0 hb, mul_zero,
    int_one_sub_cos, smul_eq_mul]
  field_simp

lemma hk_integral (a : ℝ) : ∫ t, hk a t = Real.pi * |a| := by
  have h1 : (fun t => hk a t) = fun t => hk |a| |t| := by
    funext t
    unfold hk
    rw [sq_abs, ← abs_mul, Real.cos_abs]
  rw [h1, integral_comp_abs (f := hk |a|)]
  rcases eq_or_ne a 0 with rfl | ha
  · simp [hk]
  · rw [hk_integral_Ioi_pos |a| (abs_pos.mpr ha)]
    ring

lemma fejer_eq (L t : ℝ) : fejer L t = hk L t / (Real.pi * L) := by
  unfold fejer hk
  have : 2 * Real.sin (L * t / 2) ^ 2 = 1 - Real.cos (L * t) := by
    have h1 := Real.cos_sq (L * t / 2)
    have h2 := Real.sin_sq_add_cos_sq (L * t / 2)
    have h3 : 2 * (L * t / 2) = L * t := by ring
    rw [h3] at h1
    linarith
  rw [this, div_div, mul_comm (t ^ 2)]

lemma fejer_nonneg (L t : ℝ) (hL : 0 < L) : 0 ≤ fejer L t := by
  rw [fejer_eq]
  exact div_nonneg (hk_nonneg L t) (by positivity)

lemma fejer_measurable (L : ℝ) : Measurable (fejer L) := by
  unfold fejer
  fun_prop

lemma fejer_integrable (L : ℝ) : Integrable (fejer L) := by
  have : fejer L = fun t => hk L t / (Real.pi * L) := by funext t; exact fejer_eq L t
  rw [this]
  exact (hk_integrable L).div_const _

lemma fejer_integral (L : ℝ) (hL : 0 < L) : ∫ t, fejer L t = 1 := by
  simp_rw [fejer_eq]
  rw [integral_div, hk_integral, abs_of_pos hL]
  field_simp

lemma fejer_isProbDensity (L : ℝ) (hL : 0 < L) : IsProbDensity (fejer L) :=
  ⟨fejer_measurable L, fun t => fejer_nonneg L t hL, fejer_integrable L, fejer_integral L hL⟩

lemma fejer_mul_cos_integrable (L μ : ℝ) :
    Integrable (fun t => fejer L t * Real.cos (μ * t)) := by
  have := (fejer_integrable L).bdd_mul (c := 1)
    (f := fun t => Real.cos (μ * t)) (by fun_prop)
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [mul_comm]

lemma fejer_mul_sin_integrable (L μ : ℝ) :
    Integrable (fun t => fejer L t * Real.sin (μ * t)) := by
  have := (fejer_integrable L).bdd_mul (c := 1)
    (f := fun t => Real.sin (μ * t)) (by fun_prop)
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [mul_comm]

lemma fejer_sin_integral (L μ : ℝ) : ∫ t, fejer L t * Real.sin (μ * t) = 0 := by
  have hodd : ∀ t, fejer L (-t) * Real.sin (μ * -t) = -(fejer L t * Real.sin (μ * t)) := by
    intro t
    unfold fejer
    rw [show L * -t / 2 = -(L * t / 2) by ring, show μ * -t = -(μ * t) by ring, Real.sin_neg,
      Real.sin_neg, neg_sq, neg_sq]
    ring
  have h := integral_neg_eq_self (fun t => fejer L t * Real.sin (μ * t)) volume
  simp only [hodd, integral_neg] at h
  linarith

lemma fejer_cos_pointwise (L μ t : ℝ) (hL : 0 < L) :
    fejer L t * Real.cos (μ * t) =
      (hk (L + μ) t + hk (L - μ) t - 2 * hk μ t) / (2 * Real.pi * L) := by
  rw [fejer_eq]
  unfold hk
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
    field_simp
    ring

lemma triangle_eq (L μ : ℝ) (hL : 0 < L) :
    (Real.pi * |L + μ| + Real.pi * |L - μ| - 2 * (Real.pi * |μ|)) / (2 * Real.pi * L) =
      max 0 (1 - |μ| / L) := by
  have hpi := Real.pi_pos
  rcases le_or_gt |μ| L with h | h
  · have hμ := abs_le.mp h
    rw [abs_of_nonneg (by linarith : 0 ≤ L + μ), abs_of_nonneg (by linarith : 0 ≤ L - μ),
      max_eq_right (by rw [sub_nonneg, div_le_one hL]; exact h)]
    field_simp
    ring
  · rw [max_eq_left (by rw [sub_nonpos, le_div_iff₀ hL]; linarith)]
    rcases lt_abs.mp h with h' | h'
    · rw [abs_of_nonneg (by linarith : 0 ≤ L + μ), abs_of_nonpos (by linarith : L - μ ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ μ)]
      field_simp
      ring
    · rw [abs_of_nonpos (by linarith : L + μ ≤ 0), abs_of_nonneg (by linarith : 0 ≤ L - μ),
        abs_of_nonpos (by linarith : μ ≤ 0)]
      field_simp
      ring

lemma fejer_cos_integral (L μ : ℝ) (hL : 0 < L) :
    ∫ t, fejer L t * Real.cos (μ * t) = max 0 (1 - |μ| / L) := by
  simp_rw [fejer_cos_pointwise L μ _ hL]
  have i1 : Integrable (fun t => hk (L + μ) t + hk (L - μ) t) :=
    (hk_integrable _).add (hk_integrable _)
  have i2 : Integrable (fun t => 2 * hk μ t) := (hk_integrable _).const_mul 2
  rw [integral_div, integral_sub i1 i2, integral_add (hk_integrable _) (hk_integrable _),
    integral_const_mul, hk_integral, hk_integral, hk_integral]
  exact triangle_eq L μ hL

/-! ### Part B: spectral representation -/

section Spectral

variable {d : Type} [Fintype d] [DecidableEq d]

lemma dot_mulVec_adj (U : Matrix d d ℂ) (a b : d → ℂ) :
    star a ⬝ᵥ (U *ᵥ b) = star (star U *ᵥ a) ⬝ᵥ b := by
  rw [star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose, dotProduct_mulVec]

lemma star_mulVec_dot (U : Matrix d d ℂ) (p q : d → ℂ) :
    star (U *ᵥ p) ⬝ᵥ q = star p ⬝ᵥ (star U *ᵥ q) := by
  rw [star_mulVec, ← dotProduct_mulVec, star_eq_conjTranspose]

lemma unitary_cancel (Y : Matrix d d ℂ) (hY : Y.IsHermitian) (z : d → ℂ) :
    star (hY.eigenvectorUnitary : Matrix d d ℂ) *ᵥ ((hY.eigenvectorUnitary : Matrix d d ℂ) *ᵥ z)
      = z := by
  rw [mulVec_mulVec, Unitary.coe_star_mul_self, one_mulVec]

lemma unitary_injective (Y : Matrix d d ℂ) (hY : Y.IsHermitian) (z : d → ℂ)
    (hz : (hY.eigenvectorUnitary : Matrix d d ℂ) *ᵥ z = 0) : z = 0 := by
  have := unitary_cancel Y hY z
  rw [hz, mulVec_zero] at this
  exact this.symm

lemma cfc_mulVec (Y : Matrix d d ℂ) (hY : Y.IsHermitian) (f : ℝ → ℝ) (z : d → ℂ) :
    cfc f Y *ᵥ z = (hY.eigenvectorUnitary : Matrix d d ℂ) *ᵥ
      (fun j => (f (hY.eigenvalues j) : ℂ) *
        ((star (hY.eigenvectorUnitary : Matrix d d ℂ)) *ᵥ z) j) := by
  rw [hY.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← mulVec_mulVec,
    ← mulVec_mulVec]
  congr 1
  funext j
  rw [mulVec_diagonal]
  rfl

lemma expIt_mulVec (Y : Matrix d d ℂ) (hY : Y.IsHermitian) (t : ℝ) (z : d → ℂ) :
    expIt t Y *ᵥ z = (hY.eigenvectorUnitary : Matrix d d ℂ) *ᵥ
      (fun j => Complex.exp (((t * hY.eigenvalues j : ℝ) : ℂ) * Complex.I) *
        ((star (hY.eigenvectorUnitary : Matrix d d ℂ)) *ᵥ z) j) := by
  unfold expIt
  rw [add_mulVec, smul_mulVec, cfc_mulVec Y hY, cfc_mulVec Y hY, ← mulVec_smul, ← mulVec_add]
  congr 1
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

lemma specProj_mulVec (Y : Matrix d d ℂ) (hY : Y.IsHermitian) (S : Set ℝ) (z : d → ℂ) :
    specProj S Y *ᵥ z = (hY.eigenvectorUnitary : Matrix d d ℂ) *ᵥ
      (fun j => ((S.indicator (fun _ => (1 : ℝ)) (hY.eigenvalues j) : ℝ) : ℂ) *
        ((star (hY.eigenvectorUnitary : Matrix d d ℂ)) *ᵥ z) j) := by
  unfold specProj
  rw [cfc_mulVec Y hY]

lemma re_mul_exp (c : ℂ) (θ : ℝ) :
    (c * Complex.exp ((θ : ℂ) * Complex.I)).re = c.re * Real.cos θ - c.im * Real.sin θ := by
  rw [Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_im]
  ring

lemma aux_quad (v' : d → ℂ) (H' : Matrix d d ℂ) (e f : d → ℂ) :
    star v' ⬝ᵥ (fun j => e j * (H' *ᵥ (fun k => f k * v' k)) j) =
      ∑ j, ∑ k, star (v' j) * H' j k * v' k * (e j * f k) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- the quadratic form `⟨v, e^{itY} H e^{-itY} v⟩` in the eigenbasis of `Y` -/
lemma Q_formula (Y : Matrix d d ℂ) (hY : Y.IsHermitian) (H : Matrix d d ℂ) (v : d → ℂ) (t : ℝ) :
    star v ⬝ᵥ (expIt t Y * H * expIt (-t) Y) *ᵥ v =
      ∑ j, ∑ k, (star ((star (hY.eigenvectorUnitary : Matrix d d ℂ) *ᵥ v) j) *
        (star (hY.eigenvectorUnitary : Matrix d d ℂ) * H *
          (hY.eigenvectorUnitary : Matrix d d ℂ)) j k *
        (star (hY.eigenvectorUnitary : Matrix d d ℂ) *ᵥ v) k) *
        Complex.exp ((((hY.eigenvalues j - hY.eigenvalues k) * t : ℝ) : ℂ) * Complex.I) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, expIt_mulVec Y hY (-t), expIt_mulVec Y hY t,
    dot_mulVec_adj, mulVec_mulVec, mulVec_mulVec, aux_quad]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hexp : Complex.exp ((((hY.eigenvalues j - hY.eigenvalues k) * t : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((t * hY.eigenvalues j : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-t * hY.eigenvalues k : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]

end Spectral

/-! ### Part C: the Fejér average of the quadratic form -/

section Avg

variable {d : Type} [Fintype d] [DecidableEq d]

/-- the coefficients `c_{jk} = conj(v'_j) H'_{jk} v'_k` in the eigenbasis of `Y` -/
def coef (Y : Matrix d d ℂ) (hY : Y.IsHermitian) (H : Matrix d d ℂ) (v : d → ℂ) (j k : d) : ℂ :=
  star ((star (hY.eigenvectorUnitary : Matrix d d ℂ) *ᵥ v) j) *
    (star (hY.eigenvectorUnitary : Matrix d d ℂ) * H * (hY.eigenvectorUnitary : Matrix d d ℂ)) j k *
    (star (hY.eigenvectorUnitary : Matrix d d ℂ) *ᵥ v) k

lemma g_formula (Y : Matrix d d ℂ) (hY : Y.IsHermitian) (H : Matrix d d ℂ) (v : d → ℂ)
    (L t : ℝ) :
    fejer L t * (star v ⬝ᵥ (expIt t Y * H * expIt (-t) Y) *ᵥ v).re =
      ∑ j, ∑ k, ((coef Y hY H v j k).re *
          (fejer L t * Real.cos ((hY.eigenvalues j - hY.eigenvalues k) * t)) -
        (coef Y hY H v j k).im *
          (fejer L t * Real.sin ((hY.eigenvalues j - hY.eigenvalues k) * t))) := by
  rw [Q_formula Y hY H v t, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [re_mul_exp]
  unfold coef
  ring

lemma g_term_integrable (c : ℂ) (L μ : ℝ) :
    Integrable (fun t => c.re * (fejer L t * Real.cos (μ * t)) -
      c.im * (fejer L t * Real.sin (μ * t))) :=
  ((fejer_mul_cos_integrable L μ).const_mul _).sub ((fejer_mul_sin_integrable L μ).const_mul _)

lemma g_integrable (Y : Matrix d d ℂ) (hY : Y.IsHermitian) (H : Matrix d d ℂ) (v : d → ℂ)
    (L : ℝ) :
    Integrable (fun t => fejer L t * (star v ⬝ᵥ (expIt t Y * H * expIt (-t) Y) *ᵥ v).re) := by
  simp_rw [g_formula Y hY H v L]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    g_term_integrable _ L _

lemma g_integral (Y : Matrix d d ℂ) (hY : Y.IsHermitian) (H : Matrix d d ℂ) (v : d → ℂ)
    (L : ℝ) (hL : 0 < L) :
    ∫ t, fejer L t * (star v ⬝ᵥ (expIt t Y * H * expIt (-t) Y) *ᵥ v).re =
      ∑ j, ∑ k, (coef Y hY H v j k).re *
        max 0 (1 - |hY.eigenvalues j - hY.eigenvalues k| / L) := by
  simp_rw [g_formula Y hY H v L]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => g_term_integrable _ L _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => g_term_integrable _ L _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_sub ((fejer_mul_cos_integrable L _).const_mul _)
      ((fejer_mul_sin_integrable L _).const_mul _),
    integral_const_mul, integral_const_mul, fejer_cos_integral L _ hL, fejer_sin_integral]
  ring

end Avg

/-! ### Part D: averaging over spectral windows -/

section Window

lemma chi_eq (a L x : ℝ) :
    (Set.Ico x (x + L)).indicator (fun _ => (1 : ℝ)) a =
      (Set.Ioc (a - L) a).indicator (fun _ => (1 : ℝ)) x := by
  by_cases h : x ≤ a ∧ a < x + L
  · have h1 : a ∈ Set.Ico x (x + L) := h
    have h2 : x ∈ Set.Ioc (a - L) a := ⟨by linarith [h.2], h.1⟩
    simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  · have h1 : a ∉ Set.Ico x (x + L) := h
    have h2 : x ∉ Set.Ioc (a - L) a := fun h' => h ⟨h'.2, by linarith [h'.1]⟩
    simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

lemma ind_sq (S : Set ℝ) (x : ℝ) :
    S.indicator (fun _ => (1 : ℝ)) x * S.indicator (fun _ => (1 : ℝ)) x =
      S.indicator (fun _ => (1 : ℝ)) x := by
  by_cases h : x ∈ S <;> simp [h]

lemma ind_nonneg (S : Set ℝ) (x : ℝ) : 0 ≤ S.indicator (fun _ => (1 : ℝ)) x := by
  by_cases h : x ∈ S <;> simp [h]

lemma ind_mul_ind (S T : Set ℝ) (x : ℝ) :
    S.indicator (fun _ => (1 : ℝ)) x * T.indicator (fun _ => (1 : ℝ)) x =
      (S ∩ T).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [hs, ht]

lemma Ioc_inter (a b c e : ℝ) : Set.Ioc a b ∩ Set.Ioc c e = Set.Ioc (max a c) (min b e) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ioc, max_lt_iff, le_min_iff]
  tauto

lemma int_Ioc_ind (a b : ℝ) :
    ∫ x, (Set.Ioc a b).indicator (fun _ => (1 : ℝ)) x = max (b - a) 0 := by
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul, mul_one]

lemma Ioc_ind_integrable (a b : ℝ) :
    Integrable (fun x => (Set.Ioc a b).indicator (fun _ => (1 : ℝ)) x) :=
  (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Ioc])).integrable_indicator
    measurableSet_Ioc

lemma chi_chi_eq (a b L x : ℝ) :
    (Set.Ioc (a - L) a).indicator (fun _ => (1 : ℝ)) x *
      (Set.Ioc (b - L) b).indicator (fun _ => (1 : ℝ)) x =
    (Set.Ioc (max (a - L) (b - L)) (min a b)).indicator (fun _ => (1 : ℝ)) x := by
  rw [ind_mul_ind, Ioc_inter]

lemma chi_chi_integrable (a b L : ℝ) :
    Integrable (fun x => (Set.Ioc (a - L) a).indicator (fun _ => (1 : ℝ)) x *
      (Set.Ioc (b - L) b).indicator (fun _ => (1 : ℝ)) x) := by
  simp_rw [chi_chi_eq]
  exact Ioc_ind_integrable _ _

lemma int_chi_chi (a b L : ℝ) :
    ∫ x, (Set.Ioc (a - L) a).indicator (fun _ => (1 : ℝ)) x *
      (Set.Ioc (b - L) b).indicator (fun _ => (1 : ℝ)) x = max 0 (L - |a - b|) := by
  simp_rw [chi_chi_eq]
  rw [int_Ioc_ind, max_comm]
  congr 1
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right (by linarith : a - L ≤ b - L),
      abs_of_nonpos (by linarith : a - b ≤ 0)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith : b - L ≤ a - L),
      abs_of_nonneg (by linarith : 0 ≤ a - b)]
    ring

lemma int_chi (a L : ℝ) (hL : 0 < L) :
    ∫ x, (Set.Ioc (a - L) a).indicator (fun _ => (1 : ℝ)) x = L := by
  rw [int_Ioc_ind]
  rw [max_eq_left (by linarith)]
  ring

end Window

/-! ### Part E: the window selection -/

section Select

variable {d : Type} [Fintype d] [DecidableEq d]

/-- window indicator `1(λ_j ∈ [x, x+L))` as a function of `x` -/
def chi (lam : d → ℝ) (L x : ℝ) (j : d) : ℝ :=
  (Set.Ioc (lam j - L) (lam j)).indicator (fun _ => (1 : ℝ)) x

lemma w_eq (Y : Matrix d d ℂ) (hY : Y.IsHermitian) (v : d → ℂ) (L x : ℝ) :
    specProj (Set.Ico x (x + L)) Y *ᵥ v = (hY.eigenvectorUnitary : Matrix d d ℂ) *ᵥ
      (fun j => ((chi hY.eigenvalues L x j : ℝ) : ℂ) *
        ((star (hY.eigenvectorUnitary : Matrix d d ℂ)) *ᵥ v) j) := by
  rw [specProj_mulVec Y hY]
  congr 1
  funext j
  rw [chi_eq]
  rfl

lemma quad_diag (v' : d → ℂ) (H' : Matrix d d ℂ) (χ : d → ℝ) :
    (star (fun j => (χ j : ℂ) * v' j) ⬝ᵥ (H' *ᵥ (fun j => (χ j : ℂ) * v' j))).re =
      ∑ j, ∑ k, χ j * χ k * (star (v' j) * H' j k * v' k).re := by
  simp only [dotProduct, mulVec, Pi.star_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have : star ((χ j : ℂ) * v' j) * (H' j k * ((χ k : ℂ) * v' k)) =
      ((χ j * χ k : ℝ) : ℂ) * (star (v' j) * H' j k * v' k) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [this, Complex.re_ofReal_mul]

lemma norm_diag (v' : d → ℂ) (χ : d → ℝ) :
    (star (fun j => (χ j : ℂ) * v' j) ⬝ᵥ (fun j => (χ j : ℂ) * v' j)).re =
      ∑ j, χ j * χ j * (star (v' j) * v' j).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : star ((χ j : ℂ) * v' j) * ((χ j : ℂ) * v' j) =
      ((χ j * χ j : ℝ) : ℂ) * (star (v' j) * v' j) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [this, Complex.re_ofReal_mul]

lemma normsq_re (w : d → ℂ) : (star w ⬝ᵥ w).re = ∑ i, Complex.normSq (w i) := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma normsq_pos (w : d → ℂ) (hw : w ≠ 0) : 0 < (star w ⬝ᵥ w).re := by
  rw [normsq_re]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

lemma vx_quad (w : d → ℂ) (H : Matrix d d ℂ) (hn : 0 < (star w ⬝ᵥ w).re) :
    (star (((Real.sqrt (star w ⬝ᵥ w).re)⁻¹ : ℂ) • w) ⬝ᵥ
        H *ᵥ (((Real.sqrt (star w ⬝ᵥ w).re)⁻¹ : ℂ) • w)).re =
      (star w ⬝ᵥ H *ᵥ w).re / (star w ⬝ᵥ w).re := by
  set n2 := (star w ⬝ᵥ w).re with hn2
  have hs : Real.sqrt n2 * Real.sqrt n2 = n2 := Real.mul_self_sqrt hn.le
  have hsp : 0 < Real.sqrt n2 := Real.sqrt_pos.mpr hn
  have hc : star (((Real.sqrt n2)⁻¹ : ℂ)) = (((Real.sqrt n2)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, Complex.ofReal_inv]
  rw [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, hc, smul_eq_mul, smul_eq_mul,
    ← Complex.ofReal_inv, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  rw [← mul_inv, hs, div_eq_inv_mul]

lemma window (Y : Matrix d d ℂ) (hY : Y.IsHermitian) (v : d → ℂ) (hv : IsUnitVec v)
    (H : Matrix d d ℂ) (L : ℝ) (hL : 0 < L) :
    ∃ x : ℝ, specProj (Set.Ico x (x + L)) Y *ᵥ v ≠ 0 ∧
      (star (((Real.sqrt (star (specProj (Set.Ico x (x + L)) Y *ᵥ v) ⬝ᵥ
            (specProj (Set.Ico x (x + L)) Y *ᵥ v)).re)⁻¹ : ℂ) •
          (specProj (Set.Ico x (x + L)) Y *ᵥ v)) ⬝ᵥ
        H *ᵥ (((Real.sqrt (star (specProj (Set.Ico x (x + L)) Y *ᵥ v) ⬝ᵥ
            (specProj (Set.Ico x (x + L)) Y *ᵥ v)).re)⁻¹ : ℂ) •
          (specProj (Set.Ico x (x + L)) Y *ᵥ v))).re ≤
        ∑ j, ∑ k, (coef Y hY H v j k).re *
          max 0 (1 - |hY.eigenvalues j - hY.eigenvalues k| / L) := by
  classical
  set U := (hY.eigenvectorUnitary : Matrix d d ℂ) with hU
  set lam := hY.eigenvalues with hlam
  set v' := star U *ᵥ v with hv'
  set I := ∑ j, ∑ k, (coef Y hY H v j k).re * max 0 (1 - |lam j - lam k| / L) with hIdef
  -- quadratic forms of the window vectors
  have hnorm : ∀ x, (star (specProj (Set.Ico x (x + L)) Y *ᵥ v) ⬝ᵥ
      (specProj (Set.Ico x (x + L)) Y *ᵥ v)).re =
      ∑ j, chi lam L x j * (star (v' j) * v' j).re := by
    intro x
    rw [w_eq Y hY v L x, star_mulVec_dot, unitary_cancel Y hY, norm_diag]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [chi]
    rw [ind_sq]
  have hquad : ∀ x, (star (specProj (Set.Ico x (x + L)) Y *ᵥ v) ⬝ᵥ
      H *ᵥ (specProj (Set.Ico x (x + L)) Y *ᵥ v)).re =
      ∑ j, ∑ k, chi lam L x j * chi lam L x k * (coef Y hY H v j k).re := by
    intro x
    rw [w_eq Y hY v L x, star_mulVec_dot, mulVec_mulVec, mulVec_mulVec, quad_diag]
    rfl
  -- the total weight
  have hsum1 : ∑ j, (star (v' j) * v' j).re = 1 := by
    have h1 : star v' ⬝ᵥ v' = 1 := by
      have hUU : U * star U = 1 := by
        rw [hU]
        exact Unitary.mul_star_self_of_mem hY.eigenvectorUnitary.2
      rw [hv', star_mulVec_dot, star_star, mulVec_mulVec, hUU, one_mulVec]
      exact hv
    have h2 := congrArg Complex.re h1
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at h2
    exact h2
  by_contra hcon
  have hbad : ∀ x, specProj (Set.Ico x (x + L)) Y *ᵥ v ≠ 0 →
      I * (star (specProj (Set.Ico x (x + L)) Y *ᵥ v) ⬝ᵥ
        (specProj (Set.Ico x (x + L)) Y *ᵥ v)).re <
      (star (specProj (Set.Ico x (x + L)) Y *ᵥ v) ⬝ᵥ
        H *ᵥ (specProj (Set.Ico x (x + L)) Y *ᵥ v)).re := by
    intro x hx
    have hpos := normsq_pos _ hx
    by_contra hle
    push_neg at hle
    apply hcon
    refine ⟨x, hx, ?_⟩
    rw [vx_quad _ H hpos, div_le_iff₀ hpos]
    linarith
  -- the defect function
  set φ : ℝ → ℝ := fun x =>
    ∑ j, ∑ k, (coef Y hY H v j k).re * (chi lam L x j * chi lam L x k) -
      I * ∑ j, (star (v' j) * v' j).re * chi lam L x j with hφdef
  have hφ_eq : ∀ x, φ x = (star (specProj (Set.Ico x (x + L)) Y *ᵥ v) ⬝ᵥ
        H *ᵥ (specProj (Set.Ico x (x + L)) Y *ᵥ v)).re -
      I * (star (specProj (Set.Ico x (x + L)) Y *ᵥ v) ⬝ᵥ
        (specProj (Set.Ico x (x + L)) Y *ᵥ v)).re := by
    intro x
    rw [hquad x, hnorm x, hφdef]
    simp only
    congr 1
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  have hφ_nonneg : ∀ x, 0 ≤ φ x := by
    intro x
    rw [hφ_eq x]
    by_cases hx : specProj (Set.Ico x (x + L)) Y *ᵥ v = 0
    · rw [hx]
      simp
    · linarith [hbad x hx]
  have hint1 : ∀ j k, Integrable
      (fun x => (coef Y hY H v j k).re * (chi lam L x j * chi lam L x k)) :=
    fun j k => by simp only [chi]; exact (chi_chi_integrable (lam j) (lam k) L).const_mul _
  have hint2 : ∀ j, Integrable (fun x => (star (v' j) * v' j).re * chi lam L x j) :=
    fun j => by simp only [chi]; exact (Ioc_ind_integrable (lam j - L) (lam j)).const_mul _
  have hφ_int : Integrable φ := by
    refine Integrable.sub ?_ ?_
    · exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint1 j k
    · exact (integrable_finsetSum _ fun j _ => hint2 j).const_mul _
  have hφ_integral : ∫ x, φ x = 0 := by
    rw [hφdef]
    simp only
    rw [integral_sub (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
        hint1 j k)
      ((integrable_finsetSum _ fun j _ => hint2 j).const_mul _),
      integral_const_mul,
      integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint1 j k,
      integral_finsetSum _ fun j _ => hint2 j]
    have e1 : ∀ j, ∫ x, ∑ k, (coef Y hY H v j k).re * (chi lam L x j * chi lam L x k) =
        L * ∑ k, (coef Y hY H v j k).re * max 0 (1 - |lam j - lam k| / L) := by
      intro j
      rw [integral_finsetSum _ fun k _ => hint1 j k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]
      simp only [chi]
      rw [int_chi_chi]
      have : max 0 (L - |lam j - lam k|) = L * max 0 (1 - |lam j - lam k| / L) := by
        rw [mul_max_of_nonneg _ _ hL.le, mul_zero]
        congr 1
        field_simp
      rw [this]
      ring
    have e2 : ∀ j, ∫ x, (star (v' j) * v' j).re * chi lam L x j = (star (v' j) * v' j).re * L := by
      intro j
      rw [integral_const_mul]
      simp only [chi]
      rw [int_chi _ _ hL]
    simp_rw [e1, e2]
    rw [← Finset.mul_sum, ← Finset.sum_mul, hsum1, ← hIdef]
    ring
  -- strict positivity
  obtain ⟨k, hk⟩ : ∃ k, v' k ≠ 0 := by
    by_contra hall
    push_neg at hall
    simp [hall] at hsum1
  have hsupp : Set.Ioc (lam k - L) (lam k) ⊆ Function.support φ := by
    intro x hx
    rw [Function.mem_support]
    apply ne_of_gt
    rw [hφ_eq x]
    have hne : specProj (Set.Ico x (x + L)) Y *ᵥ v ≠ 0 := by
      intro h0
      rw [w_eq Y hY v L x] at h0
      have h1 := unitary_injective Y hY _ h0
      have h2 := congrFun h1 k
      have hx' : x ∈ Set.Ioc (hY.eigenvalues k - L) (hY.eigenvalues k) := hx
      simp only [chi, Pi.zero_apply] at h2
      rw [Set.indicator_of_mem hx', Complex.ofReal_one, one_mul] at h2
      exact hk h2
    linarith [hbad x hne]
  have hpos : 0 < ∫ x, φ x := by
    rw [integral_pos_iff_support_of_nonneg (fun x => hφ_nonneg x) hφ_int]
    calc (0 : ENNReal) < volume (Set.Ioc (lam k - L) (lam k)) := by
          rw [Real.volume_Ioc]; simp [hL]
      _ ≤ volume (Function.support φ) := measure_mono hsupp
  linarith

end Select

end L314

theorem solution {d : Type} [Fintype d] [DecidableEq d] (Y : Matrix d d ℂ)
    (hY : Y.IsHermitian) (v : d → ℂ) (hv : IsUnitVec v) (H : Matrix d d ℂ)
    (hH0 : H.PosSemidef) (hH1 : (1 - H).PosSemidef) (L : ℝ) (hL : 0 < L) :
    let g : ℝ → ℝ := fun t => fejer L t * (star v ⬝ᵥ (expIt t Y * H * expIt (-t) Y) *ᵥ v).re
    MeasureTheory.Integrable g ∧
      (∃ x : ℝ, specProj (Set.Ico x (x + L)) Y *ᵥ v ≠ 0 ∧
        let w := specProj (Set.Ico x (x + L)) Y *ᵥ v
        let vx := ((Real.sqrt (star w ⬝ᵥ w).re)⁻¹ : ℂ) • w
        (star vx ⬝ᵥ H *ᵥ vx).re ≤ ∫ t, g t) ∧
      IsProbDensity (fejer L) := by
  intro g
  refine ⟨L314.g_integrable Y hY H v L, ?_, L314.fejer_isProbDensity L hL⟩
  have hI : (∫ t, g t) = ∑ j, ∑ k, (L314.coef Y hY H v j k).re *
      max 0 (1 - |hY.eigenvalues j - hY.eigenvalues k| / L) := L314.g_integral Y hY H v L hL
  rw [hI]
  exact L314.window Y hY v hv H L hL
