-- Prove2me | solution 1 for BvH16.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:46:01.208708+00:00
-- url     : https://prove2.me/submissions/65dea2ed-7a21-411f-a90e-ec5737733c1b

import Mathlib
import Definitions.hex_c9.hex_7b.Def_HighDimProb_RandomMatrices_matrixOpNorm
import Theorems.hex_e8.hex_a1.Thm_GaussianMatrix_sudakov_fernique
import Theorems.hex_e9.hex_2f.Thm_GaussianMatrix_gaussian_concentration_vector

open MeasureTheory ProbabilityTheory

namespace BvH16.P21

/-- Integrability of powers under the standard Gaussian. -/
lemma gauss_pow_int (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (k : NNReal)).integrable_norm_pow'
  have h2 : Integrable (fun x : ℝ => |x| ^ k) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs] using h
  refine h2.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]

lemma gauss_odd (k : ℕ) (hk : Odd k) : ∫ x, x ^ k ∂(gaussianReal 0 1) = 0 := by
  have h1 : ∫ x, x ^ k ∂((gaussianReal 0 1).map (fun x => -x)) =
      ∫ x, (-x) ^ k ∂(gaussianReal 0 1) :=
    integral_map (by fun_prop) (by fun_prop)
  rw [gaussianReal_map_neg, neg_zero] at h1
  simp only [hk.neg_pow, integral_neg] at h1
  linarith

lemma gauss_sq : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_eq_integral (μ := gaussianReal 0 1) (X := id) aemeasurable_id
  rw [variance_id_gaussianReal] at h
  simp only [id, integral_id_gaussianReal, sub_zero] at h
  rw [← h]; simp

lemma gauss_even_ge (m : ℕ) : 1 ≤ ∫ x, x ^ (2 * m) ∂(gaussianReal 0 1) := by
  have hb : ∀ x : ℝ, 1 + (m : ℝ) * (x ^ 2 - 1) ≤ x ^ (2 * m) := by
    intro x
    have := one_add_le_pow_of_two_add_nonneg (a := x ^ 2 - 1) (by nlinarith [sq_nonneg x]) m
    rw [pow_mul]; simpa using this
  have hi : Integrable (fun x : ℝ => 1 + (m : ℝ) * (x ^ 2 - 1)) (gaussianReal 0 1) :=
    (integrable_const _).add (((gauss_pow_int 2).sub (integrable_const _)).const_mul _)
  have := integral_mono hi (gauss_pow_int (2 * m)) hb
  have e : ∫ x, (1 + (m : ℝ) * (x ^ 2 - 1)) ∂(gaussianReal 0 1) = 1 := by
    have i2 : Integrable (fun x : ℝ => (m : ℝ) * (x ^ 2 - 1)) (gaussianReal 0 1) :=
      ((gauss_pow_int 2).sub (integrable_const _)).const_mul _
    rw [integral_add (integrable_const _) i2, integral_const_mul,
      integral_sub (gauss_pow_int 2) (integrable_const _), gauss_sq]
    simp
  linarith

lemma gauss_mom_nonneg (k : ℕ) : 0 ≤ ∫ x, x ^ k ∂(gaussianReal 0 1) := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | hk
  · rw [hm, ← two_mul]; linarith [gauss_even_ge m]
  · rw [gauss_odd k hk]

section Bdd
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma bdd_pow_int {X : Ω → ℝ} (hX : Measurable X) (hb : ∀ᵐ ω ∂P, |X ω| ≤ 1) (k : ℕ) :
    Integrable (fun ω => X ω ^ k) P := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [hb] with ω h
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) h

omit [IsProbabilityMeasure P] in
lemma sym_odd {X : Ω → ℝ} (hX : Measurable X) (hs : P.map X = P.map (fun ω => -X ω))
    (k : ℕ) (hk : Odd k) : ∫ ω, X ω ^ k ∂P = 0 := by
  have h1 : ∫ x, x ^ k ∂(P.map X) = ∫ ω, X ω ^ k ∂P :=
    integral_map hX.aemeasurable (by fun_prop)
  have h2 : ∫ x, x ^ k ∂(P.map (fun ω => -X ω)) = ∫ ω, (-X ω) ^ k ∂P :=
    integral_map hX.neg.aemeasurable (by fun_prop)
  rw [hs, h2] at h1
  simp only [hk.neg_pow, integral_neg] at h1
  linarith

lemma bdd_even {X : Ω → ℝ} (hX : Measurable X) (hb : ∀ᵐ ω ∂P, |X ω| ≤ 1)
    (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ ∫ ω, X ω ^ (2 * m) ∂P ∧ ∫ ω, X ω ^ (2 * m) ∂P ≤ ∫ ω, X ω ^ 2 ∂P := by
  refine ⟨integral_nonneg fun ω => by rw [pow_mul]; positivity, ?_⟩
  refine integral_mono_ae (bdd_pow_int hX hb _) (bdd_pow_int hX hb _) ?_
  filter_upwards [hb] with ω h
  have h2 : X ω ^ 2 ≤ 1 := by nlinarith [abs_le.mp h, sq_abs (X ω)]
  rw [pow_mul]
  calc (X ω ^ 2) ^ m ≤ (X ω ^ 2) ^ 1 :=
        pow_le_pow_of_le_one (sq_nonneg _) h2 hm
    _ = X ω ^ 2 := pow_one _

lemma bdd_sq_le {X : Ω → ℝ} (hX : Measurable X) (hb : ∀ᵐ ω ∂P, |X ω| ≤ 1) :
    ∫ ω, X ω ^ 2 ∂P ≤ 1 := by
  have : ∫ ω, X ω ^ 2 ∂P ≤ ∫ _ω, (1 : ℝ) ∂P := by
    refine integral_mono_ae (bdd_pow_int hX hb _) (integrable_const _) ?_
    filter_upwards [hb] with ω h
    nlinarith [abs_le.mp h, sq_abs (X ω)]
  simpa using this

end Bdd

end BvH16.P21


open MeasureTheory ProbabilityTheory Finset

namespace BvH16.L22
open BvH16.P21

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Monomials under the standard Gaussian product measure. -/
lemma mono_int (n : κ → ℕ) :
    Integrable (fun x : κ → ℝ => ∏ i, x i ^ n i) (Measure.pi fun _ : κ => gaussianReal 0 1) :=
  Integrable.fintype_prod (f := fun i (x : ℝ) => x ^ n i) (fun i => gauss_pow_int _)

lemma mono_integral (n : κ → ℕ) :
    ∫ x : κ → ℝ, ∏ i, x i ^ n i ∂(Measure.pi fun _ : κ => gaussianReal 0 1) =
      ∏ i, ∫ y, y ^ n i ∂(gaussianReal 0 1) :=
  integral_fintype_prod_eq_prod (f := fun i (x : ℝ) => x ^ n i)

lemma coord_eq (k : κ) (x : κ → ℝ) : x k = ∏ i, x i ^ (if k = i then 1 else 0) := by
  rw [prod_pow_boole]; simp

lemma coord2_eq (k k' : κ) (x : κ → ℝ) :
    x k * x k' = ∏ i, x i ^ ((if k = i then 1 else 0) + (if k' = i then 1 else 0)) := by
  simp_rw [pow_add, prod_mul_distrib]
  rw [← coord_eq, ← coord_eq]

lemma coord_int (k : κ) :
    Integrable (fun x : κ → ℝ => x k) (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  simp_rw [coord_eq k]; exact mono_int _

lemma coord2_int (k k' : κ) :
    Integrable (fun x : κ → ℝ => x k * x k') (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  simp_rw [coord2_eq k k']; exact mono_int _

lemma coord_mean (k : κ) :
    ∫ x : κ → ℝ, x k ∂(Measure.pi fun _ : κ => gaussianReal 0 1) = 0 := by
  simp_rw [coord_eq k]
  rw [mono_integral]
  refine prod_eq_zero (mem_univ k) ?_
  simp only [if_true]
  exact gauss_odd 1 odd_one

lemma coord2_mean (k k' : κ) :
    ∫ x : κ → ℝ, x k * x k' ∂(Measure.pi fun _ : κ => gaussianReal 0 1) =
      if k = k' then 1 else 0 := by
  simp_rw [coord2_eq k k']
  rw [mono_integral]
  by_cases h : k = k'
  · subst h
    simp only [if_true]
    rw [prod_eq_single k]
    · simp only [if_true]; norm_num; exact gauss_sq
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · simp only [h, if_false]
    refine prod_eq_zero (mem_univ k) ?_
    have h' : ¬ k' = k := Ne.symm h
    simp only [if_true, h', if_false, add_zero]
    exact gauss_odd 1 odd_one

lemma lin_int (a : κ → ℝ) :
    Integrable (fun x : κ → ℝ => ∑ k, a k * x k) (Measure.pi fun _ : κ => gaussianReal 0 1) :=
  integrable_finsetSum _ fun k _ => (coord_int k).const_mul _

lemma lin_mean (a : κ → ℝ) :
    ∫ x : κ → ℝ, ∑ k, a k * x k ∂(Measure.pi fun _ : κ => gaussianReal 0 1) = 0 := by
  rw [integral_finsetSum _ fun k _ => (coord_int k).const_mul _]
  refine sum_eq_zero fun k _ => ?_
  rw [integral_const_mul, coord_mean, mul_zero]

lemma lin_sq (a : κ → ℝ) :
    ∫ x : κ → ℝ, (∑ k, a k * x k) ^ 2 ∂(Measure.pi fun _ : κ => gaussianReal 0 1) =
      ∑ k, a k ^ 2 := by
  have h : ∀ x : κ → ℝ, (∑ k, a k * x k) ^ 2 = ∑ k, ∑ k', (a k * a k') * (x k * x k') := by
    intro x
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
    ring
  simp_rw [h]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ =>
    (coord2_int k k').const_mul _]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun k' _ => (coord2_int k k').const_mul _]
  simp_rw [integral_const_mul, coord2_mean]
  simp [sq]

/-- The identity has a Gaussian law under the standard Gaussian product measure. -/
lemma hasGaussianLaw_pi :
    HasGaussianLaw (fun x : κ → ℝ => x) (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  have hind : iIndepFun (fun k (x : κ → ℝ) => x k) (Measure.pi fun _ : κ => gaussianReal 0 1) :=
    iIndepFun_pi (X := fun _ (y : ℝ) => y) (fun _ => aemeasurable_id)
  have h1 : ∀ k, HasGaussianLaw (fun x : κ → ℝ => x k)
      (Measure.pi fun _ : κ => gaussianReal 0 1) := by
    intro k
    have hmp := measurePreserving_eval (fun _ : κ => gaussianReal 0 1) k
    have : (Measure.pi fun _ : κ => gaussianReal 0 1).map (fun x : κ → ℝ => x k) =
        gaussianReal 0 1 := hmp.map_eq
    exact ⟨by rw [this]; infer_instance⟩
  exact hind.hasGaussianLaw h1

/-- A finite family of linear functionals of a standard Gaussian vector is jointly Gaussian. -/
lemma hasGaussianLaw_lin {T : Type} [Fintype T] (A : T → κ → ℝ) :
    HasGaussianLaw (fun x : κ → ℝ => fun t => ∑ k, A t k * x k)
      (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  let L : (κ → ℝ) →L[ℝ] (T → ℝ) :=
    ContinuousLinearMap.pi fun t => ∑ k, A t k • ContinuousLinearMap.proj k
  have := (hasGaussianLaw_pi (κ := κ)).map_fun L
  have e : (fun x : κ → ℝ => fun t => ∑ k, A t k * x k) = fun x => L x := by
    funext x t
    simp [L, smul_eq_mul]
  rw [e]; exact this

end BvH16.L22


open Finset
open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator
open HighDimProb.RandomMatrices

namespace BvH16.L22

abbrev Idx (r : ℕ) := {q : Fin r × Fin r // q.1 ≤ q.2}

def sig {r : ℕ} (i j : Fin r) : Idx r := ⟨(min i j, max i j), min_le_max⟩

noncomputable def Ymat {r : ℕ} (g : Idx r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => g (sig i j)

noncomputable def coef {r : ℕ} (M : Fin r → Fin r → ℝ) (q : Idx r) : ℝ :=
  ∑ i, ∑ j, if sig i j = q then M i j else 0

variable {r : ℕ}

lemma sig_comm (i j : Fin r) : sig i j = sig j i := by
  unfold sig; congr 2 <;> simp [min_comm, max_comm]

lemma Ymat_symm (g : Idx r → ℝ) : (Ymat g).IsSymm := by
  ext i j; simp [Ymat, sig_comm]

lemma sum_coef (M : Fin r → Fin r → ℝ) (x : Idx r → ℝ) :
    ∑ i, ∑ j, M i j * x (sig i j) = ∑ q, coef M q * x q := by
  symm
  calc ∑ q, coef M q * x q = ∑ q, ∑ i, ∑ j, (if sig i j = q then M i j * x q else 0) := by
        simp only [coef, sum_mul, ite_mul, zero_mul]
    _ = ∑ i, ∑ q, ∑ j, (if sig i j = q then M i j * x q else 0) := sum_comm
    _ = ∑ i, ∑ j, ∑ q, (if sig i j = q then M i j * x q else 0) :=
        sum_congr rfl fun i _ => sum_comm
    _ = _ := by simp

lemma coef_sub (M N : Fin r → Fin r → ℝ) (q : Idx r) :
    coef (fun i j => M i j - N i j) q = coef M q - coef N q := by
  simp only [coef, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma coef_neg (M : Fin r → Fin r → ℝ) (q : Idx r) :
    coef (fun i j => -M i j) q = -coef M q := by
  simp only [coef, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma fiber_card (q : Idx r) :
    #(univ.filter fun p : Fin r × Fin r => sig p.1 p.2 = q) ≤ 2 := by
  refine (card_le_card (t := {q.1, q.1.swap}) ?_).trans card_le_two
  intro p hp
  simp only [mem_filter, mem_univ, true_and] at hp
  subst hp
  simp only [sig, mem_insert, mem_singleton]
  rcases le_total p.1 p.2 with h | h
  · left; ext <;> simp [min_eq_left h, max_eq_right h]
  · right; ext <;> simp [min_eq_right h, max_eq_left h]

lemma coef_eq_fiber (M : Fin r → Fin r → ℝ) (q : Idx r) :
    coef M q = ∑ p ∈ univ.filter (fun p : Fin r × Fin r => sig p.1 p.2 = q), M p.1 p.2 := by
  rw [sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  rfl

lemma coef_sq_le (M : Fin r → Fin r → ℝ) :
    ∑ q, coef M q ^ 2 ≤ 2 * ∑ i, ∑ j, M i j ^ 2 := by
  have h1 : ∀ q, coef M q ^ 2 ≤
      2 * ∑ p ∈ univ.filter (fun p : Fin r × Fin r => sig p.1 p.2 = q), M p.1 p.2 ^ 2 := by
    intro q
    rw [coef_eq_fiber]
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_card q)
      (sum_nonneg fun _ _ => sq_nonneg _)
  calc ∑ q, coef M q ^ 2 ≤ ∑ q, 2 * ∑ p ∈ univ.filter
          (fun p : Fin r × Fin r => sig p.1 p.2 = q), M p.1 p.2 ^ 2 := by
          gcongr with q _; exact h1 q
    _ = 2 * ∑ p : Fin r × Fin r, M p.1 p.2 ^ 2 := by
        rw [← mul_sum, Finset.sum_fiberwise]
    _ = 2 * ∑ i, ∑ j, M i j ^ 2 := by
        rw [← Finset.univ_product_univ, Finset.sum_product]

lemma tensor_sq (v : Fin r → ℝ) :
    ∑ i, ∑ j, (v i * v j) ^ 2 = (∑ i, v i ^ 2) ^ 2 := by
  rw [sq (∑ i, v i ^ 2), sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma tensor_diff_sq (s t : Fin r → ℝ) :
    ∑ i, ∑ j, (s i * s j - t i * t j) ^ 2 =
      (∑ i, s i ^ 2) ^ 2 - 2 * (∑ i, s i * t i) ^ 2 + (∑ i, t i ^ 2) ^ 2 := by
  have h : ∀ i j, (s i * s j - t i * t j) ^ 2 =
      s i ^ 2 * s j ^ 2 - 2 * ((s i * t i) * (s j * t j)) + t i ^ 2 * t j ^ 2 := by
    intro i j; ring
  simp_rw [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

lemma inner_toEuclideanLin (A : Matrix (Fin r) (Fin r) ℝ) (u : EuclideanSpace ℝ (Fin r)) :
    ⟪u, Matrix.toEuclideanLin A u⟫_ℝ = ∑ i, ∑ j, u i * u j * A i j := by
  simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ => by ring

lemma norm_sq_eucl (u : EuclideanSpace ℝ (Fin r)) : ‖u‖ ^ 2 = ∑ i, u i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp

lemma quad_Ymat (u : EuclideanSpace ℝ (Fin r)) (g : Idx r → ℝ) :
    ⟪u, Matrix.toEuclideanLin (Ymat g) u⟫_ℝ = ∑ q, coef (fun i j => u i * u j) q * g q := by
  rw [inner_toEuclideanLin, ← sum_coef]
  rfl

/-- The operator norm of a symmetric matrix is attained by its quadratic form. -/
lemma rayleigh (hr : 0 < r) (A : Matrix (Fin r) (Fin r) ℝ) (hA : A.IsSymm) :
    ∃ u : EuclideanSpace ℝ (Fin r), ‖u‖ = 1 ∧
      matrixOpNorm A = |⟪u, Matrix.toEuclideanLin A u⟫_ℝ| := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA
  set lam := hH.eigenvalues
  have hspec := hH.spectral_theorem
  have hlam : (RCLike.ofReal ∘ lam : Fin r → ℝ) = lam := by
    funext i; simp
  rw [hlam] at hspec
  have hnorm : matrixOpNorm A = ‖lam‖ := by
    change ‖A‖ = ‖lam‖
    rw [hspec, Unitary.conjStarAlgAut_apply, mul_assoc]
    have h1 := CStarRing.norm_coe_unitary_mul (E := Matrix (Fin r) (Fin r) ℝ)
      hH.eigenvectorUnitary
      (Matrix.diagonal lam * star (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ))
    have h2 := CStarRing.norm_mul_coe_unitary (E := Matrix (Fin r) (Fin r) ℝ)
      (Matrix.diagonal lam) (star hH.eigenvectorUnitary)
    rw [Unitary.coe_star] at h2
    rw [h1, h2, Matrix.l2_opNorm_diagonal]
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup _ hne (fun i => ‖lam i‖₊)
  have hnormeq : ‖lam‖ = |lam i0| := by
    rw [Pi.norm_def, hi0]; simp [Real.norm_eq_abs]
  set u := hH.eigenvectorBasis i0
  refine ⟨u, hH.eigenvectorBasis.orthonormal.1 i0, ?_⟩
  have hu : Matrix.toEuclideanLin A u = lam i0 • u := by
    have := hH.mulVec_eigenvectorBasis i0
    ext k
    have := congrFun this k
    simpa [Matrix.toEuclideanLin] using this
  rw [hnorm, hnormeq, hu, inner_smul_right, real_inner_self_eq_norm_sq,
    hH.eigenvectorBasis.orthonormal.1 i0]
  simp

/-- Finite nets of the unit sphere. -/
lemma net_exists (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : Finset (EuclideanSpace ℝ (Fin r)), (∀ v ∈ D, ‖v‖ = 1) ∧
      ∀ u : EuclideanSpace ℝ (Fin r), ‖u‖ = 1 → ∃ v ∈ D, ‖u - v‖ < δ := by
  obtain ⟨t, hts, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin r)) 1).totallyBounded δ hδ
  refine ⟨htf.toFinset, fun v hv => ?_, fun u hu => ?_⟩
  · have := hts (htf.mem_toFinset.mp hv)
    simpa using this
  · have hu' : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 := by simpa using hu
    obtain ⟨v, hv, huv⟩ := Set.mem_iUnion₂.mp (hcov hu')
    exact ⟨v, htf.mem_toFinset.mpr hv, by rw [← dist_eq_norm]; exact huv⟩

/-- Perturbation of the quadratic form. -/
lemma quad_perturb (A : Matrix (Fin r) (Fin r) ℝ) (u v : EuclideanSpace ℝ (Fin r))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |⟪u, Matrix.toEuclideanLin A u⟫_ℝ| ≤
      |⟪v, Matrix.toEuclideanLin A v⟫_ℝ| + 2 * ‖u - v‖ * matrixOpNorm A := by
  set T := Matrix.toEuclideanLin A
  have hT : ∀ x, ‖T x‖ ≤ matrixOpNorm A * ‖x‖ := fun x =>
    (LinearMap.toContinuousLinearMap T).le_opNorm x
  have hsplit : ⟪u, T u⟫_ℝ - ⟪v, T v⟫_ℝ = ⟪u - v, T u⟫_ℝ + ⟪v, T (u - v)⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right, map_sub]; ring
  have hA0 : 0 ≤ matrixOpNorm A := norm_nonneg _
  have e1 : |⟪u - v, T u⟫_ℝ| ≤ ‖u - v‖ * matrixOpNorm A := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖u - v‖ * ‖T u‖ ≤ ‖u - v‖ * (matrixOpNorm A * ‖u‖) :=
          mul_le_mul_of_nonneg_left (hT u) (norm_nonneg _)
      _ = _ := by rw [hu, mul_one]
  have e2 : |⟪v, T (u - v)⟫_ℝ| ≤ ‖u - v‖ * matrixOpNorm A := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖v‖ * ‖T (u - v)‖ ≤ ‖v‖ * (matrixOpNorm A * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left (hT _) (norm_nonneg _)
      _ = _ := by rw [hv]; ring
  have := abs_add_le ⟪u - v, T u⟫_ℝ ⟪v, T (u - v)⟫_ℝ
  rw [← hsplit] at this
  have h3 := abs_sub_abs_le_abs_sub ⟪u, T u⟫_ℝ ⟪v, T v⟫_ℝ
  linarith

end BvH16.L22


open MeasureTheory ProbabilityTheory Finset

namespace BvH16.L22

section Generic
variable {κ : Type} [Fintype κ]

lemma cs_abs (a z : κ → ℝ) :
    |∑ k, a k * z k| ≤ Real.sqrt (∑ k, a k ^ 2) * Real.sqrt (∑ k, z k ^ 2) := by
  rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- A supremum of finitely many linear functionals with coefficient norm `≤ L` is
`L`-Lipschitz. -/
lemma sup_lip {T : Type} [Fintype T] [Nonempty T] (a : T → κ → ℝ) (L : ℝ)
    (ha : ∀ t, Real.sqrt (∑ k, a t k ^ 2) ≤ L) (x y : κ → ℝ) :
    |(⨆ t, ∑ k, a t k * x k) - ⨆ t, ∑ k, a t k * y k| ≤
      L * Real.sqrt (∑ k, (x k - y k) ^ 2) := by
  have key : ∀ x y : κ → ℝ, (⨆ t, ∑ k, a t k * x k) ≤
      (⨆ t, ∑ k, a t k * y k) + L * Real.sqrt (∑ k, (x k - y k) ^ 2) := by
    intro x y
    refine ciSup_le fun t => ?_
    have h1 : ∑ k, a t k * x k = ∑ k, a t k * y k + ∑ k, a t k * (x k - y k) := by
      rw [← sum_add_distrib]; congr 1; ext k; ring
    have h2 := cs_abs (a t) (fun k => x k - y k)
    have h3 : ∑ k, a t k * y k ≤ ⨆ t, ∑ k, a t k * y k :=
      le_ciSup (f := fun t => ∑ k, a t k * y k) (Set.finite_range _).bddAbove t
    have h4 : Real.sqrt (∑ k, a t k ^ 2) * Real.sqrt (∑ k, (x k - y k) ^ 2) ≤
        L * Real.sqrt (∑ k, (x k - y k) ^ 2) :=
      mul_le_mul_of_nonneg_right (ha t) (Real.sqrt_nonneg _)
    have h5 := le_abs_self (∑ k, a t k * (x k - y k))
    linarith
  rw [abs_le]
  constructor
  · have := key y x
    have e : ∑ k, (y k - x k) ^ 2 = ∑ k, (x k - y k) ^ 2 := sum_congr rfl fun k _ => by ring
    rw [e] at this; linarith
  · have := key x y; linarith

lemma lip_integrable (f : (κ → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hLip : ∀ x y, |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2)) :
    Integrable f (Measure.pi fun _ : κ => gaussianReal 0 1) :=
  (GaussianMatrix.gaussian_concentration_vector f L hL hLip 0 le_rfl).1

end Generic

/-- The comparison process `t ↦ ⟨b_t, h⟩` has expected supremum at most `2√r`. -/
lemma comp_bound {r : ℕ} (hr : 0 < r) {T : Type} [Fintype T] [Nonempty T] (b : T → Fin r → ℝ)
    (hb : ∀ t, ∑ i, b t i ^ 2 ≤ 4) :
    ∫ h, (⨆ t, ∑ i, b t i * h i) ∂(Measure.pi fun _ : Fin r => gaussianReal 0 1) ≤
      2 * Real.sqrt r := by
  have hb2 : ∀ t, Real.sqrt (∑ i, b t i ^ 2) ≤ 2 := by
    intro t
    calc Real.sqrt (∑ i, b t i ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (hb t)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by exact_mod_cast hr)
  have hint1 : Integrable (fun h : Fin r → ℝ => ⨆ t, ∑ i, b t i * h i)
      (Measure.pi fun _ : Fin r => gaussianReal 0 1) :=
    lip_integrable _ 2 (by norm_num) (sup_lip b 2 hb2)
  have hsq : Integrable (fun h : Fin r → ℝ => ∑ i, h i * h i)
      (Measure.pi fun _ : Fin r => gaussianReal 0 1) :=
    integrable_finsetSum _ fun i _ => coord2_int i i
  have hint2 : Integrable (fun h : Fin r → ℝ => (∑ i, h i * h i) / Real.sqrt r + Real.sqrt r)
      (Measure.pi fun _ : Fin r => gaussianReal 0 1) :=
    (hsq.div_const _).add (integrable_const _)
  have hpt : ∀ h : Fin r → ℝ, (⨆ t, ∑ i, b t i * h i) ≤
      (∑ i, h i * h i) / Real.sqrt r + Real.sqrt r := by
    intro h
    have hS : 0 ≤ ∑ i, h i * h i := sum_nonneg fun i _ => mul_self_nonneg _
    have hamgm : 2 * Real.sqrt (∑ i, h i ^ 2) ≤ (∑ i, h i * h i) / Real.sqrt r + Real.sqrt r := by
      have e : ∑ i, h i ^ 2 = ∑ i, h i * h i := sum_congr rfl fun i _ => sq _
      rw [e]
      set S := ∑ i, h i * h i
      have hsS := Real.sq_sqrt hS
      have hsr2 := Real.sq_sqrt (show (0 : ℝ) ≤ r by positivity)
      rw [div_add' _ _ _ hsr.ne', le_div_iff₀ hsr]
      nlinarith [sq_nonneg (Real.sqrt S - Real.sqrt r), Real.sqrt_nonneg S]
    refine le_trans (ciSup_le fun t => ?_) hamgm
    calc ∑ i, b t i * h i ≤ |∑ i, b t i * h i| := le_abs_self _
      _ ≤ Real.sqrt (∑ i, b t i ^ 2) * Real.sqrt (∑ i, h i ^ 2) := cs_abs _ _
      _ ≤ 2 * Real.sqrt (∑ i, h i ^ 2) :=
          mul_le_mul_of_nonneg_right (hb2 t) (Real.sqrt_nonneg _)
  calc ∫ h, (⨆ t, ∑ i, b t i * h i) ∂(Measure.pi fun _ : Fin r => gaussianReal 0 1)
      ≤ ∫ h, ((∑ i, h i * h i) / Real.sqrt r + Real.sqrt r)
          ∂(Measure.pi fun _ : Fin r => gaussianReal 0 1) := integral_mono hint1 hint2 hpt
    _ = 2 * Real.sqrt r := by
        rw [integral_add (hsq.div_const _) (integrable_const _), integral_div,
          integral_finsetSum _ fun i _ => coord2_int i i]
        simp only [coord2_mean, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, integral_const, probReal_univ, smul_eq_mul, one_mul]
        have e : (r : ℝ) = Real.sqrt r * Real.sqrt r :=
          (Real.mul_self_sqrt (by positivity)).symm
        rw [div_add' _ _ _ hsr.ne', div_eq_iff hsr.ne']
        linarith

/-- Sudakov–Fernique comparison against `2 ⟨v, h⟩`. -/
lemma sf_bound {r : ℕ} (hr : 0 < r) {T : Type} [Fintype T] [Nonempty T] (A : T → Idx r → ℝ)
    (b : T → Fin r → ℝ) (hb : ∀ t, ∑ i, b t i ^ 2 ≤ 4)
    (hinc : ∀ s t, ∑ q, (A s q - A t q) ^ 2 ≤ ∑ i, (b s i - b t i) ^ 2) :
    ∫ g, (⨆ t, ∑ q, A t q * g q) ∂(Measure.pi fun _ : Idx r => gaussianReal 0 1) ≤
      2 * Real.sqrt r := by
  refine le_trans ?_ (comp_bound hr b hb)
  have hX := hasGaussianLaw_lin A
  have hY := hasGaussianLaw_lin b
  have hinc' : ∀ s t, ∫ g, (∑ q, A s q * g q - ∑ q, A t q * g q) ^ 2
      ∂(Measure.pi fun _ : Idx r => gaussianReal 0 1) ≤
      ∫ h, (∑ i, b s i * h i - ∑ i, b t i * h i) ^ 2
      ∂(Measure.pi fun _ : Fin r => gaussianReal 0 1) := ?_
  · exact GaussianMatrix.sudakov_fernique (P := Measure.pi fun _ : Idx r => gaussianReal 0 1)
      (Q := Measure.pi fun _ : Fin r => gaussianReal 0 1) (fun t g => ∑ q, A t q * g q)
      (fun t h => ∑ i, b t i * h i) hX hY (fun t => lin_mean _) (fun t => lin_mean _) hinc'
  intro s t
  have e1 : ∀ g : Idx r → ℝ, ∑ q, A s q * g q - ∑ q, A t q * g q =
      ∑ q, (A s q - A t q) * g q := by
    intro g; rw [← sum_sub_distrib]; congr 1; ext; ring
  have e2 : ∀ h : Fin r → ℝ, ∑ i, b s i * h i - ∑ i, b t i * h i =
      ∑ i, (b s i - b t i) * h i := by
    intro h; rw [← sum_sub_distrib]; congr 1; ext; ring
  simp_rw [e1, e2, lin_sq]
  exact hinc s t

end BvH16.L22


open MeasureTheory Set Real

namespace BvH16.L22

/-- The Gaussian-type integral `∫₀^∞ 2p t^{2p-1} e^{-t²/4} dt = 4^p p!`. -/
lemma gamma_int (p : ℕ) (hp : 1 ≤ p) :
    (2 * p : ℝ) * ∫ t in Ioi (0 : ℝ), t ^ ((2 * p : ℝ) - 1) * exp (-(1 / 4) * t ^ (2 : ℝ)) =
      4 ^ p * p.factorial := by
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith) (by norm_num)]
  have e1 : (2 * (p : ℝ) - 1 + 1) / 2 = p := by ring
  have e2 : -(2 * (p : ℝ) - 1 + 1) / 2 = -(p : ℝ) := by ring
  rw [e1, e2]
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  push_cast
  rw [Real.Gamma_nat_eq_factorial, Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num),
    Real.rpow_one, Real.rpow_natCast, Nat.factorial_succ]
  push_cast
  field_simp
  rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num

/-- Layer-cake: a sub-Gaussian tail `ν(U > s) ≤ e^{-s²/4}` gives `E U^{2p} ≤ 4^p p!`. -/
lemma tail_moment {α : Type*} [MeasurableSpace α] (ν : Measure α) (U : α → ℝ)
    (hU0 : ∀ x, 0 ≤ U x) (hUm : Measurable U) (p : ℕ) (hp : 1 ≤ p)
    (htail : ∀ s > 0, ν {x | s < U x} ≤ ENNReal.ofReal (exp (-s ^ 2 / 4))) :
    ∫⁻ x, ENNReal.ofReal (U x ^ (2 * p)) ∂ν ≤ ENNReal.ofReal (4 ^ p * p.factorial) := by
  have hpos : (0 : ℝ) < 2 * p := by have : (1 : ℝ) ≤ p := by exact_mod_cast hp
                                    linarith
  have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul ν (f := U)
    (Filter.Eventually.of_forall hU0) hUm.aemeasurable hpos
  have hrp : ∀ x, U x ^ (2 * (p : ℝ)) = U x ^ (2 * p) := by
    intro x; rw [← Real.rpow_natCast]; push_cast; rfl
  simp_rw [hrp] at hlc
  rw [hlc]
  have hint : IntegrableOn (fun t : ℝ => t ^ ((2 * p : ℝ) - 1) * exp (-(1 / 4) * t ^ (2 : ℝ)))
      (Ioi 0) := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) (by norm_num) (by norm_num)
  calc ENNReal.ofReal (2 * p) * ∫⁻ t in Ioi 0, ν {a | t < U a} * ENNReal.ofReal (t ^ (2 * (p : ℝ) - 1))
      ≤ ENNReal.ofReal (2 * p) * ∫⁻ t in Ioi 0,
          ENNReal.ofReal (t ^ ((2 * p : ℝ) - 1) * exp (-(1 / 4) * t ^ (2 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (setLIntegral_mono ?_ ?_) (zero_le)
        · exact (ENNReal.measurable_ofReal.comp (by fun_prop))
        · intro t ht
          have ht0 : 0 < t := ht
          calc ν {a | t < U a} * ENNReal.ofReal (t ^ (2 * (p : ℝ) - 1))
              ≤ ENNReal.ofReal (exp (-t ^ 2 / 4)) * ENNReal.ofReal (t ^ (2 * (p : ℝ) - 1)) := by
                gcongr; exact htail t ht0
            _ = _ := by
                rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
                congr 2
                rw [Real.rpow_two]; ring_nf
    _ = ENNReal.ofReal (2 * p) * ENNReal.ofReal
          (∫ t in Ioi (0 : ℝ), t ^ ((2 * p : ℝ) - 1) * exp (-(1 / 4) * t ^ (2 : ℝ))) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint]
        exact ae_restrict_of_forall_mem measurableSet_Ioi
          (fun t ht => mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (exp_pos _).le)
    _ = ENNReal.ofReal (4 ^ p * p.factorial) := by
        rw [← ENNReal.ofReal_mul hpos.le, gamma_int p hp]

end BvH16.L22


open MeasureTheory

namespace BvH16.L22

/-- Minkowski's inequality with a constant: `‖c + W‖_q ≤ c + ‖W‖_q`. -/
lemma mink {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (W : α → ℝ)
    (hW0 : ∀ x, 0 ≤ W x) (hWm : Measurable W) (c m : ℝ) (hc : 0 ≤ c) (hm : 0 ≤ m) (q : ℕ)
    (hq : 1 ≤ q) (hWq : ∫⁻ x, ENNReal.ofReal (W x ^ q) ∂ν ≤ ENNReal.ofReal (m ^ q)) :
    ∫⁻ x, ENNReal.ofReal ((c + W x) ^ q) ∂ν ≤ ENNReal.ofReal ((c + m) ^ q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpow : ∀ y : ℝ, 0 ≤ y → ENNReal.ofReal y ^ (q : ℝ) = ENNReal.ofReal (y ^ q) := by
    intro y hy
    rw [ENNReal.ofReal_rpow_of_nonneg hy hq0.le, Real.rpow_natCast]
  set f : α → ENNReal := fun _ => ENNReal.ofReal c
  set g : α → ENNReal := fun x => ENNReal.ofReal (W x)
  have hfg : ∀ x, (f + g) x ^ (q : ℝ) = ENNReal.ofReal ((c + W x) ^ q) := by
    intro x
    simp only [Pi.add_apply, f, g]
    rw [← ENNReal.ofReal_add hc (hW0 x), hpow _ (add_nonneg hc (hW0 x))]
  have hM := ENNReal.lintegral_Lp_add_le (μ := ν) (f := f) (g := g) aemeasurable_const
    (ENNReal.measurable_ofReal.comp hWm).aemeasurable hq1
  simp_rw [hfg] at hM
  have hf : (∫⁻ x, f x ^ (q : ℝ) ∂ν) ^ (1 / (q : ℝ)) = ENNReal.ofReal c := by
    simp only [f, lintegral_const, measure_univ, mul_one]
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  have hg : (∫⁻ x, g x ^ (q : ℝ) ∂ν) ^ (1 / (q : ℝ)) ≤ ENNReal.ofReal m := by
    have e : ∫⁻ x, g x ^ (q : ℝ) ∂ν = ∫⁻ x, ENNReal.ofReal (W x ^ q) ∂ν := by
      congr 1; funext x; exact hpow _ (hW0 x)
    rw [e]
    calc (∫⁻ x, ENNReal.ofReal (W x ^ q) ∂ν) ^ (1 / (q : ℝ))
        ≤ ENNReal.ofReal (m ^ q) ^ (1 / (q : ℝ)) :=
          ENNReal.rpow_le_rpow hWq (by positivity)
      _ = ENNReal.ofReal m := by
          rw [← hpow m hm, ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  rw [hf] at hM
  have hM2 : (∫⁻ x, ENNReal.ofReal ((c + W x) ^ q) ∂ν) ^ (1 / (q : ℝ)) ≤
      ENNReal.ofReal (c + m) := by
    rw [ENNReal.ofReal_add hc hm]
    exact hM.trans (add_le_add_right hg _)
  set X := ∫⁻ x, ENNReal.ofReal ((c + W x) ^ q) ∂ν
  have hX : X = (X ^ (1 / (q : ℝ))) ^ (q : ℝ) := by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  rw [hX, ← hpow _ (add_nonneg hc hm)]
  exact ENNReal.rpow_le_rpow hM2 hq0.le

end BvH16.L22


open MeasureTheory ProbabilityTheory Finset
open scoped InnerProductSpace

namespace BvH16.L22

variable {r : ℕ}

lemma A_sq (t : EuclideanSpace ℝ (Fin r)) (ht : ‖t‖ = 1) :
    Real.sqrt (∑ q, coef (fun i j => t i * t j) q ^ 2) ≤ Real.sqrt 2 := by
  apply Real.sqrt_le_sqrt
  have h1 := coef_sq_le (fun i j => t i * t j)
  rw [tensor_sq, ← norm_sq_eucl, ht] at h1
  simpa using h1

lemma A_inc (s t : EuclideanSpace ℝ (Fin r)) (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) :
    ∑ q, (coef (fun i j => s i * s j) q - coef (fun i j => t i * t j) q) ^ 2 ≤
      ∑ i, (2 * s i - 2 * t i) ^ 2 := by
  simp_rw [← coef_sub]
  refine (coef_sq_le _).trans ?_
  rw [tensor_diff_sq, ← norm_sq_eucl, ← norm_sq_eucl, hs, ht]
  have e : ∑ i, (2 * s i - 2 * t i) ^ 2 =
      4 * (∑ i, s i ^ 2) - 8 * (∑ i, s i * t i) + 4 * (∑ i, t i ^ 2) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => by ring
  rw [e, ← norm_sq_eucl, ← norm_sq_eucl, hs, ht]
  nlinarith [sq_nonneg (1 - ∑ i, s i * t i)]

lemma b_sq (t : EuclideanSpace ℝ (Fin r)) (ht : ‖t‖ = 1) : ∑ i, (2 * t i) ^ 2 ≤ 4 := by
  have : ∑ i, (2 * t i) ^ 2 = 4 * ∑ i, t i ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
  rw [this, ← norm_sq_eucl, ht]; norm_num

/-- Deviation moments from Gaussian concentration. -/
lemma dev_moment {ι : Type} [Fintype ι] (f : (ι → ℝ) → ℝ)
    (hLip : ∀ x y, |f x - f y| ≤ Real.sqrt 2 * Real.sqrt (∑ i, (x i - y i) ^ 2))
    (hfm : Measurable f) (p : ℕ) (hp : 1 ≤ p) :
    ∫⁻ x, ENNReal.ofReal (max (f x - ∫ y, f y ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) 0
        ^ (2 * p)) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      ENNReal.ofReal (4 ^ p * p.factorial) := by
  set ν := Measure.pi fun _ : ι => gaussianReal 0 1
  set μf := ∫ y, f y ∂ν
  refine tail_moment ν (fun x => max (f x - μf) 0) (fun x => le_max_right _ _)
    ((hfm.sub_const _).max measurable_const) p hp ?_
  intro s hs
  have hc := (GaussianMatrix.gaussian_concentration_vector f (Real.sqrt 2)
    (by positivity) hLip (s / Real.sqrt 2) (by positivity)).2
  have hs2 : Real.sqrt 2 * (s / Real.sqrt 2) = s := by
    field_simp
  rw [hs2] at hc
  refine le_trans (measure_mono ?_) (hc.trans ?_)
  · intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    have : s < f x - μf := by
      rcases le_total (f x - μf) 0 with h | h
      · rw [max_eq_right h] at hx; linarith
      · rw [max_eq_left h] at hx; exact hx
    linarith
  · apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring_nf; rfl

end BvH16.L22


open MeasureTheory ProbabilityTheory Finset
open scoped InnerProductSpace
open HighDimProb.RandomMatrices

namespace BvH16.L22

variable {r : ℕ}

lemma continuous_opN_Y : Continuous (fun g : Idx r → ℝ => matrixOpNorm (Ymat g)) := by
  unfold matrixOpNorm
  have hL : Continuous (fun M : Fin r → Fin r → ℝ =>
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.of M)) :
        EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r))) := by
    let T : (Fin r → Fin r → ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
      (LinearMap.toContinuousLinearMap.toLinearMap).comp
        ((Matrix.toEuclideanLin.toLinearMap).comp (Matrix.ofLinearEquiv ℝ).toLinearMap)
    exact T.continuous_of_finiteDimensional
  have hg : Continuous (fun g : Idx r → ℝ => fun i j : Fin r => g (sig i j)) := by fun_prop
  exact continuous_norm.comp (hL.comp hg)

/-- Coefficients of the quadratic forms indexed by the net. -/
noncomputable def Acf (D : Finset (EuclideanSpace ℝ (Fin r))) (t : D) (q : Idx r) : ℝ :=
  coef (fun i j => t.1 i * t.1 j) q

noncomputable def fpl (D : Finset (EuclideanSpace ℝ (Fin r))) (g : Idx r → ℝ) : ℝ :=
  ⨆ t : D, ∑ q, Acf D t q * g q

noncomputable def fmi (D : Finset (EuclideanSpace ℝ (Fin r))) (g : Idx r → ℝ) : ℝ :=
  ⨆ t : D, ∑ q, (-Acf D t q) * g q

section Net
variable (D : Finset (EuclideanSpace ℝ (Fin r))) [Nonempty D] (hD : ∀ v ∈ D, ‖v‖ = 1)
include hD

lemma fpl_lip (x y : Idx r → ℝ) :
    |fpl D x - fpl D y| ≤ Real.sqrt 2 * Real.sqrt (∑ q, (x q - y q) ^ 2) :=
  sup_lip (Acf D) _ (fun t => A_sq t.1 (hD t.1 t.2)) x y

lemma fmi_lip (x y : Idx r → ℝ) :
    |fmi D x - fmi D y| ≤ Real.sqrt 2 * Real.sqrt (∑ q, (x q - y q) ^ 2) := by
  refine sup_lip (fun t q => -Acf D t q) _ (fun t => ?_) x y
  simp only [neg_sq]
  exact A_sq t.1 (hD t.1 t.2)

omit hD in
lemma fpl_meas : Measurable (fpl D) :=
  Measurable.iSup fun t => Finset.measurable_sum _ fun q _ =>
    (measurable_pi_apply q).const_mul _

omit hD in
lemma fmi_meas : Measurable (fmi D) :=
  Measurable.iSup fun t => Finset.measurable_sum _ fun q _ =>
    (measurable_pi_apply q).const_mul _

lemma fpl_mean (hr : 0 < r) :
    ∫ g, fpl D g ∂(Measure.pi fun _ : Idx r => gaussianReal 0 1) ≤ 2 * Real.sqrt r :=
  sf_bound hr (Acf D) (fun t i => 2 * t.1 i) (fun t => b_sq t.1 (hD t.1 t.2))
    (fun s t => A_inc s.1 t.1 (hD s.1 s.2) (hD t.1 t.2))

lemma fmi_mean (hr : 0 < r) :
    ∫ g, fmi D g ∂(Measure.pi fun _ : Idx r => gaussianReal 0 1) ≤ 2 * Real.sqrt r := by
  refine sf_bound hr (fun t q => -Acf D t q) (fun t i => 2 * t.1 i)
    (fun t => b_sq t.1 (hD t.1 t.2)) (fun s t => ?_)
  have e : ∀ q, (-Acf D s q - -Acf D t q) ^ 2 = (Acf D s q - Acf D t q) ^ 2 := fun q => by ring
  simp_rw [e]
  exact A_inc s.1 t.1 (hD s.1 s.2) (hD t.1 t.2)

/-- The positive deviation of the two suprema. -/
noncomputable def Wd (g : Idx r → ℝ) : ℝ :=
  max (max (fpl D g - ∫ y, fpl D y ∂(Measure.pi fun _ : Idx r => gaussianReal 0 1)) 0)
    (max (fmi D g - ∫ y, fmi D y ∂(Measure.pi fun _ : Idx r => gaussianReal 0 1)) 0)

omit hD in
lemma Wd_nonneg (g : Idx r → ℝ) : 0 ≤ Wd D g :=
  le_max_of_le_left (le_max_right _ _)

omit hD in
lemma Wd_meas : Measurable (Wd D) :=
  (((fpl_meas D).sub_const _).max measurable_const).max
    (((fmi_meas D).sub_const _).max measurable_const)

lemma Wd_moment (p : ℕ) (hp : 1 ≤ p) :
    ∫⁻ g, ENNReal.ofReal (Wd D g ^ (2 * p)) ∂(Measure.pi fun _ : Idx r => gaussianReal 0 1) ≤
      ENNReal.ofReal ((2 * Real.sqrt (2 * p)) ^ (2 * p)) := by
  set ν := Measure.pi fun _ : Idx r => gaussianReal 0 1
  have h1 := dev_moment (fpl D) (fpl_lip D hD) (fpl_meas D) p hp
  have h2 := dev_moment (fmi D) (fmi_lip D hD) (fmi_meas D) p hp
  have hpt : ∀ g, ENNReal.ofReal (Wd D g ^ (2 * p)) ≤
      ENNReal.ofReal (max (fpl D g - ∫ y, fpl D y ∂ν) 0 ^ (2 * p)) +
      ENNReal.ofReal (max (fmi D g - ∫ y, fmi D y ∂ν) 0 ^ (2 * p)) := by
    intro g
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold Wd
    rcases le_total (max (fpl D g - ∫ y, fpl D y ∂ν) 0)
      (max (fmi D g - ∫ y, fmi D y ∂ν) 0) with h | h
    · rw [max_eq_right h]
      have : 0 ≤ max (fpl D g - ∫ y, fpl D y ∂ν) 0 ^ (2 * p) := by positivity
      linarith
    · rw [max_eq_left h]
      have : 0 ≤ max (fmi D g - ∫ y, fmi D y ∂ν) 0 ^ (2 * p) := by positivity
      linarith
  calc ∫⁻ g, ENNReal.ofReal (Wd D g ^ (2 * p)) ∂ν
      ≤ ∫⁻ g, (ENNReal.ofReal (max (fpl D g - ∫ y, fpl D y ∂ν) 0 ^ (2 * p)) +
          ENNReal.ofReal (max (fmi D g - ∫ y, fmi D y ∂ν) 0 ^ (2 * p))) ∂ν := lintegral_mono hpt
    _ = (∫⁻ g, ENNReal.ofReal (max (fpl D g - ∫ y, fpl D y ∂ν) 0 ^ (2 * p)) ∂ν) +
          ∫⁻ g, ENNReal.ofReal (max (fmi D g - ∫ y, fmi D y ∂ν) 0 ^ (2 * p)) ∂ν := by
        refine lintegral_add_left ?_ _
        exact ENNReal.measurable_ofReal.comp
          ((((fpl_meas D).sub_const _).max measurable_const).pow_const _)
    _ ≤ ENNReal.ofReal (4 ^ p * p.factorial) + ENNReal.ofReal (4 ^ p * p.factorial) :=
        add_le_add h1 h2
    _ ≤ ENNReal.ofReal ((2 * Real.sqrt (2 * p)) ^ (2 * p)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have e : (2 * Real.sqrt (2 * p)) ^ (2 * p) = (8 : ℝ) ^ p * (p : ℝ) ^ p := by
          rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity), ← mul_pow]
          ring
        rw [e]
        have hf : (p.factorial : ℝ) ≤ (p : ℝ) ^ p := by exact_mod_cast Nat.factorial_le_pow p
        have h2p : (2 : ℝ) ≤ 2 ^ p := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
        have e8 : (8 : ℝ) ^ p = 2 ^ p * 4 ^ p := by rw [← mul_pow]; norm_num
        rw [e8]
        have h4 : (0 : ℝ) ≤ 4 ^ p := by positivity
        have hf0 : (0 : ℝ) ≤ p.factorial := by positivity
        nlinarith [mul_le_mul h2p hf hf0 (by positivity)]

/-- Pointwise net bound: `(1 - 2δ)‖Y‖ ≤ 2√r + W`. -/
lemma net_pointwise (hr : 0 < r) (δ : ℝ)
    (hnet : ∀ u : EuclideanSpace ℝ (Fin r), ‖u‖ = 1 → ∃ v ∈ D, ‖u - v‖ < δ)
    (g : Idx r → ℝ) :
    (1 - 2 * δ) * matrixOpNorm (Ymat g) ≤ 2 * Real.sqrt r + Wd D g := by
  set ν := Measure.pi fun _ : Idx r => gaussianReal 0 1
  obtain ⟨u, hu, hYu⟩ := rayleigh hr (Ymat g) (Ymat_symm g)
  obtain ⟨v, hvD, huv⟩ := hnet u hu
  have hv := hD v hvD
  have hpert := quad_perturb (Ymat g) u v hu hv
  have hY0 : 0 ≤ matrixOpNorm (Ymat g) := norm_nonneg _
  have hQv : ⟪v, Matrix.toEuclideanLin (Ymat g) v⟫_ℝ = ∑ q, Acf D ⟨v, hvD⟩ q * g q := by
    rw [quad_Ymat]; rfl
  have hp1 : ∑ q, Acf D ⟨v, hvD⟩ q * g q ≤ fpl D g :=
    le_ciSup (f := fun t : D => ∑ q, Acf D t q * g q) (Set.finite_range _).bddAbove ⟨v, hvD⟩
  have hm1 : ∑ q, (-Acf D ⟨v, hvD⟩ q) * g q ≤ fmi D g :=
    le_ciSup (f := fun t : D => ∑ q, (-Acf D t q) * g q) (Set.finite_range _).bddAbove ⟨v, hvD⟩
  have hneg : ∑ q, (-Acf D ⟨v, hvD⟩ q) * g q = -∑ q, Acf D ⟨v, hvD⟩ q * g q := by
    rw [← sum_neg_distrib]; congr 1; ext; ring
  have hEp := fpl_mean D hD hr
  have hEm := fmi_mean D hD hr
  have hWp : fpl D g - ∫ y, fpl D y ∂ν ≤ Wd D g :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hWm : fmi D g - ∫ y, fmi D y ∂ν ≤ Wd D g :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have habs : |⟪v, Matrix.toEuclideanLin (Ymat g) v⟫_ℝ| ≤ 2 * Real.sqrt r + Wd D g := by
    rw [hQv, abs_le]
    constructor <;> linarith
  have h2 : 2 * ‖u - v‖ * matrixOpNorm (Ymat g) ≤ 2 * δ * matrixOpNorm (Ymat g) := by
    have := huv.le
    nlinarith
  rw [← hYu] at hpert
  nlinarith

end Net

lemma delta_bound (hr : 0 < r) (p : ℕ) (hp : 1 ≤ p) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∫⁻ g, ENNReal.ofReal (((1 - 2 * δ) * matrixOpNorm (Ymat g)) ^ (2 * p))
        ∂(Measure.pi fun _ : Idx r => gaussianReal 0 1) ≤
      ENNReal.ofReal ((2 * Real.sqrt r + 2 * Real.sqrt (2 * p)) ^ (2 * p)) := by
  obtain ⟨D, hD, hnet⟩ := net_exists (r := r) δ hδ
  have hne : Nonempty D := by
    obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin r), ‖u‖ = 1 :=
      ⟨EuclideanSpace.single ⟨0, hr⟩ 1, by simp⟩
    obtain ⟨v, hv, -⟩ := hnet u hu
    exact ⟨⟨v, hv⟩⟩
  calc ∫⁻ g, ENNReal.ofReal (((1 - 2 * δ) * matrixOpNorm (Ymat g)) ^ (2 * p))
        ∂(Measure.pi fun _ : Idx r => gaussianReal 0 1)
      ≤ ∫⁻ g, ENNReal.ofReal ((2 * Real.sqrt r + Wd D g) ^ (2 * p))
        ∂(Measure.pi fun _ : Idx r => gaussianReal 0 1) := by
        refine lintegral_mono fun g => ENNReal.ofReal_le_ofReal ?_
        exact pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _))
          (net_pointwise D hD hr δ hnet g) _
    _ ≤ _ := mink _ (Wd D) (Wd_nonneg D) (Wd_meas D) (2 * Real.sqrt r)
        (2 * Real.sqrt (2 * p)) (by positivity) (by positivity) (2 * p) (by omega)
        (Wd_moment D hD p hp)

theorem main (r p : ℕ) (hp : 2 ≤ p) :
    Integrable (fun g : {q : Fin r × Fin r // q.1 ≤ q.2} → ℝ =>
        matrixOpNorm (Matrix.of fun i j => g ⟨(min i j, max i j), min_le_max⟩) ^ (2 * p))
      (Measure.pi fun _ => gaussianReal 0 1) ∧
    ∫ g, matrixOpNorm (Matrix.of fun i j => g ⟨(min i j, max i j), min_le_max⟩) ^ (2 * p)
        ∂(Measure.pi fun _ : {q : Fin r × Fin r // q.1 ≤ q.2} => gaussianReal 0 1) ≤
      (2 * Real.sqrt r + 2 * Real.sqrt (2 * p)) ^ (2 * p) := by
  change Integrable (fun g : Idx r → ℝ => matrixOpNorm (Ymat g) ^ (2 * p))
      (Measure.pi fun _ => gaussianReal 0 1) ∧
    ∫ g, matrixOpNorm (Ymat g) ^ (2 * p) ∂(Measure.pi fun _ : Idx r => gaussianReal 0 1) ≤
      (2 * Real.sqrt r + 2 * Real.sqrt (2 * p)) ^ (2 * p)
  set γ := Measure.pi fun _ : Idx r => gaussianReal 0 1
  set B := (2 * Real.sqrt r + 2 * Real.sqrt (2 * p)) ^ (2 * p) with hBdef
  have hB : 0 ≤ B := by positivity
  rcases Nat.eq_zero_or_pos r with hr0 | hr
  · subst hr0
    have h0 : ∀ g : Idx 0 → ℝ, matrixOpNorm (Ymat g) = 0 := by
      intro g
      have : Ymat g = 0 := Subsingleton.elim _ _
      rw [this]; simp [matrixOpNorm]
    simp only [h0, zero_pow (by omega : 2 * p ≠ 0)]
    exact ⟨integrable_zero _ _ _, by simp only [integral_zero]; exact hB⟩
  · set N : (Idx r → ℝ) → ℝ := fun g => matrixOpNorm (Ymat g) ^ (2 * p) with hNdef
    have hN0 : ∀ g, 0 ≤ N g := fun g => pow_nonneg (norm_nonneg _) _
    have hNm : Measurable N := (continuous_opN_Y.pow _).measurable
    have hscale : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        ENNReal.ofReal ((1 - 2 * δ) ^ (2 * p)) * ∫⁻ g, ENNReal.ofReal (N g) ∂γ ≤
          ENNReal.ofReal B := by
      intro δ h1 h2
      rw [← lintegral_const_mul _ hNm.ennreal_ofReal]
      refine le_trans (le_of_eq ?_) (delta_bound hr p (by omega) δ h1 h2)
      congr 1; funext g
      rw [← ENNReal.ofReal_mul (by
        have : 0 ≤ 1 - 2 * δ := by linarith
        positivity), mul_pow]
    have hfin : ∫⁻ g, ENNReal.ofReal (N g) ∂γ ≠ ⊤ := by
      intro htop
      have := hscale (1 / 4) (by norm_num) (by norm_num)
      rw [htop, ENNReal.mul_top (by
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)] at this
      exact ENNReal.ofReal_ne_top (top_le_iff.mp this)
    have hint : Integrable N γ := by
      have := integrable_toReal_of_lintegral_ne_top
        (ENNReal.measurable_ofReal.comp hNm).aemeasurable hfin
      refine this.congr (Filter.Eventually.of_forall fun g => ?_)
      simp [ENNReal.toReal_ofReal (hN0 g)]
    refine ⟨hint, ?_⟩
    have hI : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → (1 - 2 * δ) ^ (2 * p) * ∫ g, N g ∂γ ≤ B := by
      intro δ h1 h2
      have := hscale δ h1 h2
      have h12 : 0 ≤ 1 - 2 * δ := by linarith
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hN0),
        ← ENNReal.ofReal_mul (by positivity)] at this
      exact (ENNReal.ofReal_le_ofReal_iff hB).mp this
    have hlim : Filter.Tendsto
        (fun n : ℕ => (1 - 2 * (1 / 4 * (1 / ((n : ℝ) + 1)))) ^ (2 * p) * ∫ g, N g ∂γ)
        Filter.atTop (nhds ((1 - 2 * (1 / 4 * 0)) ^ (2 * p) * ∫ g, N g ∂γ)) :=
      ((((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 4)).const_mul 2).const_sub
        1).pow _).mul_const _
    simp only [mul_zero, sub_zero, one_pow, one_mul] at hlim
    refine le_of_tendsto' hlim fun n => hI _ (by positivity) ?_
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith

end BvH16.L22


open scoped Matrix
open HighDimProb.RandomMatrices
open MeasureTheory ProbabilityTheory

theorem solution (r p : ℕ) (hp : 2 ≤ p) :
    Integrable (fun g : {q : Fin r × Fin r // q.1 ≤ q.2} → ℝ =>
        matrixOpNorm (Matrix.of fun i j => g ⟨(min i j, max i j), min_le_max⟩) ^ (2 * p))
      (Measure.pi fun _ => gaussianReal 0 1) ∧
    ∫ g, matrixOpNorm (Matrix.of fun i j => g ⟨(min i j, max i j), min_le_max⟩) ^ (2 * p)
        ∂(Measure.pi fun _ : {q : Fin r × Fin r // q.1 ≤ q.2} => gaussianReal 0 1) ≤
      (2 * Real.sqrt r + 2 * Real.sqrt (2 * p)) ^ (2 * p) :=
  BvH16.L22.main r p hp
