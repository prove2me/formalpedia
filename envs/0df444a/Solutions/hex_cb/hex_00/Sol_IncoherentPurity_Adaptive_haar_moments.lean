-- Prove2me | solution 1 for IncoherentPurity.Adaptive.haar_moments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:22:34.969025+00:00
-- url     : https://prove2.me/submissions/0b9b82b3-24f3-48f7-a53d-d445e1b7992d

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

/-! Solution of `haar_moments` (Lemma 2.5): Haar tensor moments
`E (|v⟩⟨v|)^{⊗r} = Σ_π W_π / (d(d+1)⋯(d+r-1))`, proved for any law of the first column of a
left-invariant random unitary. -/

variable {d : ℕ}

def aux_hm_col (hd : 0 < d) (U : Unitary d) : Fin d → ℂ := fun i => U.val i ⟨0, hd⟩

lemma aux_hm_col_cont (hd : 0 < d) : Continuous (aux_hm_col hd) :=
  continuous_pi fun i => continuous_subtype_val.matrix_elem i _

lemma aux_hm_pureHaar (hd : 0 < d) (H : HaarBasis d) :
    pureHaar H = H.law.map (aux_hm_col hd) := by
  simp [pureHaar, hd]; rfl

lemma aux_hm_integrable (hd : 0 < d) (H : HaarBasis d) (F : (Fin d → ℂ) → ℂ)
    (hF : Continuous F) : Integrable F (pureHaar H) := by
  have := H.probability
  rw [aux_hm_pureHaar hd H,
    integrable_map_measure hF.aestronglyMeasurable (aux_hm_col_cont hd).measurable.aemeasurable]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin d → ℂ) 1).exists_bound_of_continuousOn
    hF.continuousOn
  refine Integrable.of_bound ((hF.comp (aux_hm_col_cont hd)).aestronglyMeasurable) C
    (Filter.Eventually.of_forall fun U => ?_)
  apply hC
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => entry_norm_bound_of_unitary U.2 _ _

lemma aux_hm_integral (hd : 0 < d) (H : HaarBasis d) (F : (Fin d → ℂ) → ℂ)
    (hF : Continuous F) : ∫ v, F v ∂pureHaar H = ∫ U, F (aux_hm_col hd U) ∂H.law := by
  rw [aux_hm_pureHaar hd H,
    integral_map (aux_hm_col_cont hd).measurable.aemeasurable hF.aestronglyMeasurable]

lemma aux_hm_invariant (hd : 0 < d) (H : HaarBasis d) (W : Unitary d) (F : (Fin d → ℂ) → ℂ)
    (hF : Continuous F) : ∫ v, F (W.val *ᵥ v) ∂pureHaar H = ∫ v, F v ∂pureHaar H := by
  rw [aux_hm_integral hd H (fun v => F (W.val *ᵥ v))
      (hF.comp (continuous_const.matrix_mulVec continuous_id)),
    aux_hm_integral hd H F hF]
  have h1 : ∀ U : Unitary d, W.val *ᵥ aux_hm_col hd U = aux_hm_col hd (W * U) := by
    intro U; funext i; simp [aux_hm_col, Matrix.mulVec, Matrix.mul_apply, dotProduct]
  simp_rw [h1]
  have hm : Continuous (fun V : Unitary d => W * V) := continuous_const.mul continuous_id
  conv_rhs => rw [← H.invariant W]
  exact (integral_map hm.measurable.aemeasurable
    ((hF.comp (aux_hm_col_cont hd)).aestronglyMeasurable)).symm

lemma aux_hm_congr (hd : 0 < d) (H : HaarBasis d) (F G : (Fin d → ℂ) → ℂ)
    (hF : Continuous F) (hG : Continuous G)
    (h : ∀ U, F (aux_hm_col hd U) = G (aux_hm_col hd U)) :
    ∫ v, F v ∂pureHaar H = ∫ v, G v ∂pureHaar H := by
  rw [aux_hm_integral hd H F hF, aux_hm_integral hd H G hG]
  simp_rw [h]

lemma aux_hm_unit (hd : 0 < d) (U : Unitary d) :
    ∑ i, aux_hm_col hd U i * star (aux_hm_col hd U i) = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.2) ⟨0, hd⟩) ⟨0, hd⟩
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  rw [← h]
  simp [aux_hm_col, mul_comm]

lemma aux_hm_int_one (hd : 0 < d) (H : HaarBasis d) : ∫ _v, (1 : ℂ) ∂pureHaar H = 1 := by
  have := H.probability
  rw [aux_hm_integral hd H _ continuous_const]
  simp

lemma aux_hm_tp_cont {r : ℕ} (I J : Fin r → Fin d) :
    Continuous (fun v : Fin d → ℂ => tensorPower (outer v) r I J) := by
  unfold tensorPower outer; fun_prop

lemma aux_hm_exists_unitary (hd : 0 < d) (u : Fin d → ℂ) (hu : ∑ i, ‖u i‖ ^ 2 = 1) :
    ∃ W : Unitary d, ∀ i, W.val i ⟨0, hd⟩ = u i := by
  classical
  let x : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 u
  have hx : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [x, hu]
  have hon : Orthonormal ℂ (({⟨0, hd⟩} : Set (Fin d)).domRestrict (fun _ => x)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi; subst hj
    simp only [inner_self_eq_norm_sq_to_K, if_true]
    change ((‖x‖ : ℝ) : ℂ) ^ 2 = 1
    rw [hx]; norm_num
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨⟨(EuclideanSpace.basisFun (Fin d) ℂ).toBasis.toMatrix b,
    (EuclideanSpace.basisFun (Fin d) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩, ?_⟩
  intro i
  have := hb ⟨0, hd⟩ rfl
  simp [Module.Basis.toMatrix_apply, this, x]
/-- occupation numbers of a tuple -/
def aux_hm_cnt {r d : ℕ} (I : Fin r → Fin d) : Fin d →₀ ℕ := ∑ k, Finsupp.single (I k) 1

lemma aux_hm_cnt_apply {r d : ℕ} (I : Fin r → Fin d) (i : Fin d) :
    aux_hm_cnt I i = (Finset.univ.filter (fun k => I k = i)).card := by
  classical
  simp [aux_hm_cnt, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

lemma aux_hm_cnt_comp {r d : ℕ} (I : Fin r → Fin d) (σ : Equiv.Perm (Fin r)) :
    aux_hm_cnt (I ∘ σ) = aux_hm_cnt I := by
  unfold aux_hm_cnt
  exact Equiv.sum_comp σ (fun k => Finsupp.single (I k) 1)

lemma aux_hm_exists_perm {r d : ℕ} (I J : Fin r → Fin d) (h : aux_hm_cnt I = aux_hm_cnt J) :
    ∃ σ : Equiv.Perm (Fin r), J = I ∘ σ := by
  classical
  have hc : ∀ i, Fintype.card {k // J k = i} = Fintype.card {k // I k = i} := by
    intro i
    rw [Fintype.card_subtype, Fintype.card_subtype, ← aux_hm_cnt_apply, ← aux_hm_cnt_apply, h]
  let e : ∀ i, {k // J k = i} ≃ {k // I k = i} := fun i => Fintype.equivOfCardEq (hc i)
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  funext k
  exact (Equiv.ofFiberEquiv_map e k).symm

lemma aux_hm_prod_X {r d : ℕ} (I : Fin r → Fin d) :
    (∏ k, (MvPolynomial.X (I k) : MvPolynomial (Fin d) ℂ)) = MvPolynomial.monomial (aux_hm_cnt I) 1 := by
  simp [aux_hm_cnt, MvPolynomial.X, MvPolynomial.monomial_sum_one]

lemma aux_hm_zero {r d : ℕ} (T : (Fin r → Fin d) → (Fin r → Fin d) → ℂ)
    (ha : ∀ I J, aux_hm_cnt I ≠ aux_hm_cnt J → T I J = 0)
    (hb1 : ∀ I J (σ : Equiv.Perm (Fin r)), T (I ∘ σ) J = T I J)
    (hb2 : ∀ I J (σ : Equiv.Perm (Fin r)), T I (J ∘ σ) = T I J)
    (hc : ∀ s : Fin d → ℝ,
      ∑ I, ∑ J, T I J * (∏ k, (s (I k) : ℂ)) * ∏ k, (s (J k) : ℂ) = 0) :
    ∀ I J, T I J = 0 := by
  classical
  let P : MvPolynomial (Fin d) ℂ := ∑ I, ∑ J, MvPolynomial.C (T I J) *
    (∏ k, MvPolynomial.X (I k)) * ∏ k, MvPolynomial.X (J k)
  have hP : P = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range ((↑) : ℝ → ℂ))
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) (fun x hx => ?_)
    have hx' : ∀ i, ∃ t : ℝ, (t : ℂ) = x i := fun i => hx i (Set.mem_univ i)
    choose s hs using hx'
    have : x = fun i => (s i : ℂ) := funext fun i => (hs i).symm
    subst this
    simp only [P, map_sum, map_mul, map_prod, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero]
    exact hc s
  have hdiag : ∀ I0, T I0 I0 = 0 := by
    intro I0
    have hco := congrArg (MvPolynomial.coeff (aux_hm_cnt I0 + aux_hm_cnt I0)) hP
    simp only [P, MvPolynomial.coeff_sum, aux_hm_prod_X, mul_assoc, MvPolynomial.monomial_mul,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero, one_mul] at hco
    have key : ∀ I J, T I J * (if aux_hm_cnt I + aux_hm_cnt J = aux_hm_cnt I0 + aux_hm_cnt I0
        then (1 : ℂ) else 0) = ((if aux_hm_cnt I = aux_hm_cnt I0 then (1 : ℂ) else 0) *
          (if aux_hm_cnt J = aux_hm_cnt I0 then (1 : ℂ) else 0)) * T I0 I0 := by
      intro I J
      by_cases hIJ : aux_hm_cnt I = aux_hm_cnt J
      · have hiff : aux_hm_cnt I + aux_hm_cnt J = aux_hm_cnt I0 + aux_hm_cnt I0 ↔
            aux_hm_cnt I = aux_hm_cnt I0 := by
          rw [← hIJ]
          constructor
          · intro h; ext i; have := DFunLike.congr_fun h i; simp at this; omega
          · intro h; rw [h]
        by_cases h0 : aux_hm_cnt I = aux_hm_cnt I0
        · obtain ⟨σ, hσ⟩ := aux_hm_exists_perm I0 I h0.symm
          obtain ⟨τ, hτ⟩ := aux_hm_exists_perm I0 J (h0.symm.trans hIJ)
          rw [if_pos (hiff.mpr h0), if_pos h0, if_pos (hIJ ▸ h0), hσ, hτ, hb1, hb2]
          ring
        · rw [if_neg (fun h => h0 (hiff.mp h)), if_neg h0]; ring
      · rw [ha I J hIJ]
        by_cases h0 : aux_hm_cnt I = aux_hm_cnt I0
        · rw [if_neg (show ¬ aux_hm_cnt J = aux_hm_cnt I0 from fun h => hIJ (h0.trans h.symm))]; ring
        · rw [if_neg h0]; ring
    simp_rw [key, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul] at hco
    have hN : (∑ I : Fin r → Fin d, (if aux_hm_cnt I = aux_hm_cnt I0 then (1 : ℂ) else 0)) ≠ 0 := by
      rw [Finset.sum_boole]
      have : I0 ∈ Finset.univ.filter (fun I => aux_hm_cnt I = aux_hm_cnt I0) := by simp
      exact_mod_cast (Finset.card_pos.mpr ⟨I0, this⟩).ne'
    rcases mul_eq_zero.mp hco with h | h
    · exact absurd h (mul_ne_zero hN hN)
    · exact h
  intro I J
  by_cases hIJ : aux_hm_cnt I = aux_hm_cnt J
  · obtain ⟨σ, hσ⟩ := aux_hm_exists_perm I J hIJ
    rw [hσ, hb2, hdiag]
  · exact ha I J hIJ

lemma aux_hm_tp_eq {r : ℕ} (v : Fin d → ℂ) (I J : Fin r → Fin d) :
    tensorPower (outer v) r I J = (∏ k, v (I k)) * ∏ k, star (v (J k)) := by
  simp [tensorPower, outer, Finset.prod_mul_distrib]

lemma aux_hm_prod_ite {r : ℕ} (I : Fin r → Fin d) (i : Fin d) (z : ℂ) :
    ∏ k, (if I k = i then z else 1) = z ^ (aux_hm_cnt I i) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, aux_hm_cnt_apply]

lemma aux_hm_phase (hd : 0 < d) (H : HaarBasis d) {r : ℕ} (I J : Fin r → Fin d)
    (h : aux_hm_cnt I ≠ aux_hm_cnt J) :
    ∫ v, tensorPower (outer v) r I J ∂pureHaar H = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, aux_hm_cnt I i ≠ aux_hm_cnt J i := by
    by_contra hc; push Not at hc; exact h (Finsupp.ext hc)
  set a := aux_hm_cnt I i with ha
  set b := aux_hm_cnt J i with hb
  have hab : ((a : ℝ) - b) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi)
  set t : ℝ := Real.pi / ((a : ℝ) - b) with ht
  set z : ℂ := Complex.exp (t * Complex.I) with hzdef
  have hs : star z = Complex.exp (-(t * Complex.I)) := by
    rw [hzdef, Complex.star_def, ← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  have hz : star z * z = 1 := by
    rw [hs, hzdef, ← Complex.exp_add]; simp
  have hzab : z ^ a * (star z) ^ b = -1 := by
    rw [hs, hzdef, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have h2 : ((a : ℂ) - b) * (t : ℂ) = Real.pi := by
      have : ((a : ℝ) - b) * t = Real.pi := by rw [ht]; field_simp
      exact_mod_cast this
    have h3 : (a : ℂ) * (t * Complex.I) + b * (-(t * Complex.I)) = Real.pi * Complex.I := by
      linear_combination Complex.I * h2
    rw [h3, Complex.exp_pi_mul_I]
  let φ : Fin d → ℂ := fun j => if j = i then z else 1
  have hφ : ∀ j, star (φ j) * φ j = 1 := by
    intro j
    by_cases hj : j = i
    · simp only [φ, hj, if_true]; exact hz
    · simp [φ, hj]
  let D : Unitary d := ⟨Matrix.diagonal φ, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext j
    exact hφ j⟩
  have key : ∀ v : Fin d → ℂ, tensorPower (outer (D.val *ᵥ v)) r I J =
      -1 * tensorPower (outer v) r I J := by
    intro v
    simp only [aux_hm_tp_eq, D, Matrix.mulVec_diagonal, star_mul', Finset.prod_mul_distrib]
    have e1 : ∏ k, φ (I k) = z ^ a := aux_hm_prod_ite I i z
    have e2 : ∏ k, star (φ (J k)) = star z ^ b := by
      rw [← aux_hm_prod_ite J i (star z)]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : J k = i <;> simp [φ, hk]
    rw [e1, e2, ← hzab]
    ring
  have := aux_hm_invariant hd H D _ (aux_hm_tp_cont I J)
  simp_rw [key] at this
  rw [integral_const_mul] at this
  linear_combination (-1/2 : ℂ) * this

def aux_hm_c (H : HaarBasis d) (hd : 0 < d) (r : ℕ) : ℂ :=
  ∫ v, (v ⟨0, hd⟩ * star (v ⟨0, hd⟩)) ^ r ∂pureHaar H

lemma aux_hm_symbol (hd : 0 < d) (H : HaarBasis d) (r : ℕ) (s : Fin d → ℝ) :
    ∫ v, (∑ i, (s i : ℂ) * v i) ^ r * (∑ i, (s i : ℂ) * star (v i)) ^ r ∂pureHaar H
      = aux_hm_c H hd r * (∑ i, (s i : ℂ) ^ 2) ^ r := by
  have hnn : 0 ≤ ∑ i, s i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hs0 : ∑ i, s i ^ 2 = 0
  · have hs : ∀ i, s i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (s j))).mp hs0 i
        (Finset.mem_univ _)
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    simp only [hs, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
    rcases r with _ | r
    · simp [aux_hm_c]
    · simp
  · set ν := Real.sqrt (∑ i, s i ^ 2) with hνdef
    have hν : 0 < ν := Real.sqrt_pos.mpr (lt_of_le_of_ne hnn (Ne.symm hs0))
    have hν2 : ν ^ 2 = ∑ i, s i ^ 2 := Real.sq_sqrt hnn
    let u : Fin d → ℂ := fun i => ((s i / ν : ℝ) : ℂ)
    have hu : ∑ i, ‖u i‖ ^ 2 = 1 := by
      simp only [u, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, ← Finset.sum_div, ← hν2]
      field_simp
    obtain ⟨W, hW⟩ := aux_hm_exists_unitary hd u hu
    have hW' : ∀ v : Fin d → ℂ, ((star W).val *ᵥ v) ⟨0, hd⟩ = ∑ i, u i * v i := by
      intro v
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (star W).val ⟨0, hd⟩ i = star (W.val i ⟨0, hd⟩) := by
        rw [Unitary.coe_star, Matrix.star_apply]
      rw [this, hW]
      simp [u, Complex.conj_ofReal]
    have hpt : ∀ v : Fin d → ℂ,
        (∑ i, (s i : ℂ) * v i) ^ r * (∑ i, (s i : ℂ) * star (v i)) ^ r =
        (∑ i, (s i : ℂ) ^ 2) ^ r * (fun w : Fin d → ℂ => (w ⟨0, hd⟩ * star (w ⟨0, hd⟩)) ^ r)
          ((star W).val *ᵥ v) := by
      intro v
      simp only [hW']
      have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
      have e1 : ∑ i, (s i : ℂ) * v i = ν * ∑ i, u i * v i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        simp only [u]; push_cast; field_simp
      have e2 : ∑ i, (s i : ℂ) * star (v i) = ν * star (∑ i, u i * v i) := by
        rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        simp only [u, star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; field_simp
      have e3 : (∑ i, (s i : ℂ) ^ 2) = (ν : ℂ) ^ 2 := by
        have : ((ν ^ 2 : ℝ) : ℂ) = ((∑ i, s i ^ 2 : ℝ) : ℂ) := by rw [hν2]
        push_cast at this; exact this.symm
      rw [e1, e2, e3]; ring
    simp_rw [hpt]
    rw [integral_const_mul,
      aux_hm_invariant hd H (star W) (fun w : Fin d → ℂ => (w ⟨0, hd⟩ * star (w ⟨0, hd⟩)) ^ r)
        (by fun_prop), aux_hm_c, mul_comm]

lemma aux_hm_M_symbol (hd : 0 < d) (H : HaarBasis d) (r : ℕ) (s : Fin d → ℝ) :
    ∑ I : Fin r → Fin d, ∑ J : Fin r → Fin d, (∫ v, tensorPower (outer v) r I J ∂pureHaar H) *
      (∏ k, (s (I k) : ℂ)) * ∏ k, (s (J k) : ℂ) = aux_hm_c H hd r * (∑ i, (s i : ℂ) ^ 2) ^ r := by
  rw [← aux_hm_symbol hd H r s]
  have hpt : ∀ v : Fin d → ℂ,
      (∑ i, (s i : ℂ) * v i) ^ r * (∑ i, (s i : ℂ) * star (v i)) ^ r =
      ∑ I : Fin r → Fin d, ∑ J : Fin r → Fin d, tensorPower (outer v) r I J *
        (∏ k, (s (I k) : ℂ)) * ∏ k, (s (J k) : ℂ) := by
    intro v
    rw [Fintype.sum_pow, Fintype.sum_pow, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    rw [aux_hm_tp_eq]; simp only [Finset.prod_mul_distrib]; ring
  simp_rw [hpt]
  have hc : ∀ I J : Fin r → Fin d, Continuous (fun v : Fin d → ℂ => tensorPower (outer v) r I J *
      (∏ k, (s (I k) : ℂ)) * ∏ k, (s (J k) : ℂ)) :=
    fun I J => ((aux_hm_tp_cont I J).mul continuous_const).mul continuous_const
  rw [integral_finsetSum _ (fun I _ => integrable_finsetSum _ fun J _ =>
    aux_hm_integrable hd H _ (hc I J))]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [integral_finsetSum _ (fun J _ => aux_hm_integrable hd H _ (hc I J))]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [integral_mul_const, integral_mul_const]

lemma aux_hm_pOp {r : ℕ} (π : Equiv.Perm (Fin r)) (I J : Fin r → Fin d) [Decidable (I = J ∘ π.symm)] :
    permutationOp d r π I J = if I = J ∘ π.symm then 1 else 0 := by
  unfold permutationOp; congr

lemma aux_hm_R_symbol (r : ℕ) (s : Fin d → ℝ) :
    ∑ I : Fin r → Fin d, ∑ J : Fin r → Fin d, (∑ π : Equiv.Perm (Fin r), permutationOp d r π I J) *
      (∏ k, (s (I k) : ℂ)) * ∏ k, (s (J k) : ℂ) = (r.factorial : ℂ) * (∑ i, (s i : ℂ) ^ 2) ^ r := by
  classical
  have h1 : ∀ (J : Fin r → Fin d) (π : Equiv.Perm (Fin r)), ∑ I : Fin r → Fin d,
      permutationOp d r π I J * (∏ k, (s (I k) : ℂ)) * ∏ k, (s (J k) : ℂ) =
        (∏ k, (s (J k) : ℂ)) ^ 2 := by
    intro J π
    rw [Finset.sum_eq_single (J ∘ π.symm)]
    · rw [aux_hm_pOp, if_pos rfl, one_mul, sq]
      congr 1
      exact Equiv.prod_comp π.symm (fun k => (s (J k) : ℂ))
    · intro I _ hI; rw [aux_hm_pOp, if_neg hI]; ring
    · simp
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r → Fin d))) (t := (Finset.univ : Finset (Equiv.Perm (Fin r)))), h1]
  rw [Fintype.sum_pow]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_pow]

lemma aux_hm_R_cnt {r : ℕ} (π : Equiv.Perm (Fin r)) (I J : Fin r → Fin d)
    (h : aux_hm_cnt I ≠ aux_hm_cnt J) : permutationOp d r π I J = 0 := by
  classical
  rw [aux_hm_pOp, if_neg]
  intro hIJ
  exact h (by rw [hIJ, aux_hm_cnt_comp])

lemma aux_hm_struct (hd : 0 < d) (H : HaarBasis d) (r : ℕ) (I J : Fin r → Fin d) :
    ∫ v, tensorPower (outer v) r I J ∂pureHaar H =
      aux_hm_c H hd r / (r.factorial : ℂ) * ∑ π : Equiv.Perm (Fin r), permutationOp d r π I J := by
  classical
  have hfac : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  have key := aux_hm_zero (fun I J => ∫ v, tensorPower (outer v) r I J ∂pureHaar H -
      aux_hm_c H hd r / (r.factorial : ℂ) * ∑ π : Equiv.Perm (Fin r), permutationOp d r π I J)
    ?_ ?_ ?_ ?_ I J
  · exact sub_eq_zero.mp key
  · intro I J h
    simp only [aux_hm_phase hd H I J h, aux_hm_R_cnt _ I J h, Finset.sum_const_zero, mul_zero,
      sub_zero]
  · intro I J σ
    have e1 : ∫ v, tensorPower (outer v) r (I ∘ σ) J ∂pureHaar H =
        ∫ v, tensorPower (outer v) r I J ∂pureHaar H := by
      congr 1; funext v
      rw [aux_hm_tp_eq, aux_hm_tp_eq]
      congr 1
      exact Equiv.prod_comp σ (fun k => v (I k))
    have e2 : ∑ π : Equiv.Perm (Fin r), permutationOp d r π (I ∘ σ) J =
        ∑ π : Equiv.Perm (Fin r), permutationOp d r π I J := by
      rw [← Equiv.sum_comp (Equiv.mulLeft σ⁻¹)]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [aux_hm_pOp, aux_hm_pOp]
      have hs : ((Equiv.mulLeft σ⁻¹) π).symm = π.symm * σ := by
        rw [Equiv.coe_mulLeft, ← Equiv.Perm.inv_def, _root_.mul_inv_rev, inv_inv, Equiv.Perm.inv_def]
      have hiff : (I ∘ σ = J ∘ ((Equiv.mulLeft σ⁻¹) π).symm) ↔ (I = J ∘ π.symm) := by
        rw [hs, Equiv.Perm.coe_mul, ← Function.comp_assoc]
        exact σ.surjective.injective_comp_right.eq_iff
      by_cases h : I = J ∘ π.symm
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    simp only [e1, e2]
  · intro I J σ
    have e1 : ∫ v, tensorPower (outer v) r I (J ∘ σ) ∂pureHaar H =
        ∫ v, tensorPower (outer v) r I J ∂pureHaar H := by
      congr 1; funext v
      rw [aux_hm_tp_eq, aux_hm_tp_eq]
      congr 1
      exact Equiv.prod_comp σ (fun k => star (v (J k)))
    have e2 : ∑ π : Equiv.Perm (Fin r), permutationOp d r π I (J ∘ σ) =
        ∑ π : Equiv.Perm (Fin r), permutationOp d r π I J := by
      rw [← Equiv.sum_comp (Equiv.mulRight σ⁻¹) (fun π => permutationOp d r π I J)]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [aux_hm_pOp, aux_hm_pOp]
      have hs : ((Equiv.mulRight σ⁻¹) π).symm = σ * π.symm := by
        rw [Equiv.coe_mulRight, ← Equiv.Perm.inv_def, _root_.mul_inv_rev, inv_inv, Equiv.Perm.inv_def]
      rw [hs, Equiv.Perm.coe_mul, ← Function.comp_assoc]
    simp only [e1, e2]
  · intro s
    have hM := aux_hm_M_symbol hd H r s
    have hR := aux_hm_R_symbol (d := d) r s
    have hsplit : ∀ I J : Fin r → Fin d,
        (∫ v, tensorPower (outer v) r I J ∂pureHaar H -
          aux_hm_c H hd r / (r.factorial : ℂ) * ∑ π : Equiv.Perm (Fin r), permutationOp d r π I J) *
          (∏ k, (s (I k) : ℂ)) * ∏ k, (s (J k) : ℂ) =
        (∫ v, tensorPower (outer v) r I J ∂pureHaar H) * (∏ k, (s (I k) : ℂ)) *
          ∏ k, (s (J k) : ℂ) - aux_hm_c H hd r / (r.factorial : ℂ) *
          ((∑ π : Equiv.Perm (Fin r), permutationOp d r π I J) * (∏ k, (s (I k) : ℂ)) *
          ∏ k, (s (J k) : ℂ)) := by intro I J; ring
    rw [Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => hsplit I J]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hM, hR]
    field_simp
    ring

def aux_hm_x (hd : 0 < d) (r : ℕ) (i : Fin d) : Fin (r + 1) → Fin d :=
  Fin.cons i (fun _ => ⟨0, hd⟩)

lemma aux_hm_count (hd : 0 < d) (r : ℕ) (i : Fin d) :
    ∑ π : Equiv.Perm (Fin (r + 1)), permutationOp d (r + 1) π (aux_hm_x hd r i) (aux_hm_x hd r i)
      = (r.factorial : ℂ) * (1 + if i = ⟨0, hd⟩ then (r : ℂ) else 0) := by
  classical
  by_cases hi : i = ⟨0, hd⟩
  · subst hi
    have hx : aux_hm_x hd r ⟨0, hd⟩ = fun _ => ⟨0, hd⟩ := by
      funext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp [aux_hm_x]
    have h1 : ∀ π : Equiv.Perm (Fin (r + 1)),
        permutationOp d (r + 1) π (aux_hm_x hd r ⟨0, hd⟩) (aux_hm_x hd r ⟨0, hd⟩) = 1 := by
      intro π; rw [aux_hm_pOp, if_pos]; rw [hx]; rfl
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Nat.factorial_succ, if_true, nsmul_eq_mul, mul_one]
    push_cast; ring
  · have hiff : ∀ π : Equiv.Perm (Fin (r + 1)),
        (aux_hm_x hd r i = aux_hm_x hd r i ∘ π.symm) ↔ π 0 = 0 := by
      intro π
      constructor
      · intro h
        by_contra h0
        have h0' : π.symm 0 ≠ 0 := by
          intro h'; rw [Equiv.symm_apply_eq] at h'; exact h0 h'.symm
        have := congrFun h 0
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr h0'
        simp only [Function.comp_apply, ← hj, aux_hm_x, Fin.cons_zero, Fin.cons_succ] at this
        exact hi this
      · intro h
        have h0 : π.symm 0 = 0 := by rw [Equiv.symm_apply_eq]; exact h.symm
        funext k
        refine Fin.cases ?_ (fun j => ?_) k
        · simp [h0]
        · have hne : π.symm j.succ ≠ 0 := by
            intro h'; rw [Equiv.symm_apply_eq, h] at h'; exact Fin.succ_ne_zero j h'
          obtain ⟨j', hj'⟩ := Fin.exists_succ_eq.mpr hne
          simp only [Function.comp_apply, ← hj', aux_hm_x, Fin.cons_succ]
    have h1 : ∀ π : Equiv.Perm (Fin (r + 1)),
        permutationOp d (r + 1) π (aux_hm_x hd r i) (aux_hm_x hd r i) =
          if π 0 = 0 then 1 else 0 := by
      intro π; rw [aux_hm_pOp]
      by_cases h : π 0 = 0
      · rw [if_pos ((hiff π).mpr h), if_pos h]
      · rw [if_neg (fun h' => h ((hiff π).mp h')), if_neg h]
    simp only [h1, if_neg hi, add_zero, mul_one]
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
    simp only [Equiv.Perm.decomposeFin_symm_apply_zero]
    rw [Finset.sum_eq_single (0 : Fin (r + 1))]
    · simp [Finset.card_univ, Fintype.card_perm]
    · intro p _ hp; simp [hp]
    · simp

lemma aux_hm_c_succ (hd : 0 < d) (H : HaarBasis d) (r : ℕ) :
    aux_hm_c H hd r * ((r : ℂ) + 1) = aux_hm_c H hd (r + 1) * ((d : ℂ) + r) := by
  classical
  have h1 : aux_hm_c H hd r =
      ∑ i, ∫ v, tensorPower (outer v) (r + 1) (aux_hm_x hd r i) (aux_hm_x hd r i) ∂pureHaar H := by
    rw [← integral_finsetSum _ (fun i _ => aux_hm_integrable hd H _ (aux_hm_tp_cont _ _))]
    unfold aux_hm_c
    apply aux_hm_congr hd H _ _ (by fun_prop)
      (continuous_finsetSum _ fun i _ => aux_hm_tp_cont _ _)
    intro U
    have hpt : ∀ v : Fin d → ℂ, ∀ i, tensorPower (outer v) (r + 1) (aux_hm_x hd r i)
        (aux_hm_x hd r i) = (v i * star (v i)) * (v ⟨0, hd⟩ * star (v ⟨0, hd⟩)) ^ r := by
      intro v i
      simp [tensorPower, outer, Fin.prod_univ_succ, aux_hm_x]
    simp only [hpt, ← Finset.sum_mul, aux_hm_unit hd U, one_mul]
  rw [h1]
  simp only [aux_hm_struct hd H (r + 1), aux_hm_count hd r, ← Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.mem_univ, if_true,
    nsmul_eq_mul, mul_one, Nat.factorial_succ]
  have hfac : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  have hr1 : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  push_cast
  field_simp

lemma aux_hm_c_val (hd : 0 < d) (H : HaarBasis d) (r : ℕ) :
    aux_hm_c H hd r = (r.factorial : ℂ) / ∏ j : Fin r, ((d : ℂ) + j) := by
  induction r with
  | zero =>
    simp [aux_hm_c, aux_hm_int_one hd H]
  | succ r ih =>
    have h := aux_hm_c_succ hd H r
    rw [ih] at h
    have hP : ∀ n : ℕ, ∏ j : Fin n, ((d : ℂ) + j) ≠ 0 := by
      intro n
      rw [Finset.prod_ne_zero_iff]
      intro j _
      exact_mod_cast (show d + (j : ℕ) ≠ 0 by omega)
    have hdr : ((d : ℂ) + r) ≠ 0 := by exact_mod_cast (show d + r ≠ 0 by omega)
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.factorial_succ]
    have hP' := hP r
    rw [eq_div_iff (mul_ne_zero hP' hdr)]
    field_simp at h
    push_cast
    linear_combination (-1 : ℂ) * h

theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (r : ℕ) :
  (∀ i j, Integrable (fun v => tensorPower (outer v) r i j) (pureHaar H)) ∧
  (Matrix.of fun i j => ∫ v, tensorPower (outer v) r i j ∂pureHaar H) =
    (1 / (∏ j : Fin r, ((d : ℝ) + j))) • ∑ π : Equiv.Perm (Fin r), permutationOp d r π := by
  refine ⟨fun i j => aux_hm_integrable hd H _ (aux_hm_tp_cont i j), ?_⟩
  ext I J
  rw [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, aux_hm_struct hd H r I J,
    aux_hm_c_val hd H r, Complex.real_smul]
  have hfac : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  push_cast
  field_simp
