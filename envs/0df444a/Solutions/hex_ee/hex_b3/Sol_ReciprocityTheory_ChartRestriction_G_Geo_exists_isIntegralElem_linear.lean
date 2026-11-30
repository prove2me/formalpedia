-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.exists_isIntegralElem_linear
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:24:08.993662+00:00
-- url     : https://prove2.me/submissions/9b7dbf83-c867-4196-ae2c-4d659c730bdb

import Definitions.hex_ba.hex_a0.Def_Lemmata_FirstBlockLemmaA_Imports
import Definitions.hex_69.hex_b4.Def_Lemmata_GeneralBFactMore_Imports
import Definitions.hex_7b.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodD
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial
noncomputable section
variable {k : Type*} [Field k]

lemma isint {R : Type*} [CommRing R] [Algebra k R] [Infinite k] {r : ℕ}
    (ℓ : Fin (r + 1) → R) (F : MvPolynomial (Fin (r + 1)) k) (hF : F ≠ 0) (h : aeval ℓ F = 0) :
    ∃ lam : Fin r → k, IntOver k (fun i => ℓ i.succ - lam i • ℓ 0) (ℓ 0) := by
  classical
  set d := F.totalDegree with hd
  have key : ∀ i : Fin (r+1), ∀ lam : Fin r → k, (substFun lam i).natDegree ≤ 1 := by
    intro i lam
    unfold substFun
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [Polynomial.natDegree_X_le]
    · simp only [Fin.cons_succ]
      exact Polynomial.natDegree_linear_le
  have c1 : ∀ i : Fin (r+1), ∀ lam : Fin r → k, (substFun lam i).coeff 1 = C (Fin.cons (α := fun _ => k) 1 lam i) := by
    intro i lam
    unfold substFun
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp [Polynomial.coeff_C]
  have cpow : ∀ (p : Polynomial (MvPolynomial (Fin r) k)) (e : ℕ), p.natDegree ≤ 1 → (p^e).coeff e = (p.coeff 1)^e := by
    intro p e hp
    have := Polynomial.coeff_pow_of_natDegree_le (m := e) (n := 1) hp
    rwa [mul_one] at this
  have degpow : ∀ (p : Polynomial (MvPolynomial (Fin r) k)) (e : ℕ), p.natDegree ≤ 1 → (p^e).natDegree ≤ e := by
    intro p e hp
    refine Polynomial.natDegree_pow_le.trans ?_
    exact (Nat.mul_le_mul_left _ hp).trans (mul_one e).le
  have cprod : ∀ (lam : Fin r → k) (e : Fin (r+1) → ℕ) (s : Finset (Fin (r+1))),
      (∏ i ∈ s, substFun lam i ^ e i).natDegree ≤ ∑ i ∈ s, e i ∧
      (∏ i ∈ s, substFun lam i ^ e i).coeff (∑ i ∈ s, e i) = C (∏ i ∈ s, (Fin.cons (α := fun _ => k) 1 lam i) ^ e i) := by
    intro lam e s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
      have h1 := degpow _ (e a) (key a lam)
      refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add h1 ih.1), ?_⟩
      rw [Polynomial.coeff_mul_add_eq_of_natDegree_le h1 ih.1, cpow _ _ (key a lam), c1, ih.2, map_mul, map_pow]
  have expand : ∀ lam : Fin r → k, (subst lam F).coeff d =
      C (∑ m ∈ F.support, if (∑ i, m i) = d then F.coeff m * ∏ i, (Fin.cons (α := fun _ => k) 1 lam i) ^ m i else 0) := by
    intro lam
    unfold subst
    conv_lhs => rw [F.as_sum, map_sum]
    rw [Polynomial.finsetSum_coeff, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r) k), Polynomial.algebraMap_apply, Polynomial.coeff_C_mul]
    have hle : ∑ i, m i ≤ d := by
      have := le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    split
    · rename_i he
      rw [← he, (cprod lam m Finset.univ).2, map_mul]
      rfl
    · rename_i he
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (cprod lam m Finset.univ).1 (lt_of_le_of_ne hle he)), mul_zero, map_zero]
  -- dehomogenised top part
  set G : MvPolynomial (Fin r) k := ∑ m ∈ F.support, if (∑ i, m i) = d then monomial (Finsupp.tail m) (F.coeff m) else 0 with hG
  have hGne : G ≠ 0 := by
    have hsne : F.support.Nonempty := support_nonempty.mpr hF
    obtain ⟨m0, hm0, hmax⟩ := Finset.exists_mem_eq_sup F.support hsne (fun s => s.sum fun _ e => e)
    have hm0d : ∑ i, m0 i = d := by
      rw [hd, totalDegree, hmax, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    intro h0
    have h1 := congrArg (coeff (Finsupp.tail m0)) h0
    rw [coeff_zero, hG, coeff_sum, Finset.sum_eq_single m0] at h1
    · rw [if_pos hm0d, coeff_monomial, if_pos rfl] at h1
      exact (mem_support_iff.mp hm0) h1
    · intro m _ hne
      split
      · rename_i he
        rw [coeff_monomial, if_neg]
        intro ht
        apply hne
        have hs : ∀ i : Fin r, m i.succ = m0 i.succ := fun i => by
          have := DFunLike.congr_fun ht i
          simpa [Finsupp.tail_apply] using this
        ext j
        refine Fin.cases ?_ hs j
        rw [Fin.sum_univ_succ] at he hm0d
        simp only [hs] at he
        omega
      · simp
    · exact fun h => absurd hm0 h
  obtain ⟨lam, hlam⟩ : ∃ lam : Fin r → k, eval lam G ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hGne (MvPolynomial.funext fun x => by rw [hc x, map_zero])
  set a := eval lam G with ha
  have hc : (subst lam F).coeff d = C a := by
    rw [expand, ha, hG, map_sum (eval lam)]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    split
    · rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
      simp [Finsupp.tail_apply]
    · simp
  have hdeg : (subst lam F).natDegree ≤ d := by
    unfold subst
    conv_lhs => rw [F.as_sum, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r) k), Polynomial.algebraMap_apply]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((cprod lam m Finset.univ).1.trans ?_)
    have := le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  refine ⟨lam, C a⁻¹ |> fun u => Polynomial.C u * subst lam F, ?_, ?_⟩
  · refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one d ((Polynomial.natDegree_C_mul_le _ _).trans hdeg) ?_
    rw [Polynomial.coeff_C_mul, hc, ← map_mul, inv_mul_cancel₀ hlam, map_one]
  · set ℓ' : Fin r → R := fun i => ℓ i.succ - lam i • ℓ 0 with hl
    rw [Polynomial.eval₂_mul]
    have : Polynomial.eval₂ ((aeval ℓ' : MvPolynomial (Fin r) k →ₐ[k] R) : MvPolynomial (Fin r) k →+* R) (ℓ 0) (subst lam F) = 0 := by
      let φ : Polynomial (MvPolynomial (Fin r) k) →ₐ[k] R :=
        { Polynomial.eval₂RingHom ((aeval ℓ' : MvPolynomial (Fin r) k →ₐ[k] R) : MvPolynomial (Fin r) k →+* R) (ℓ 0) with
          commutes' := fun c => by
            simp [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r) k) (Polynomial (MvPolynomial (Fin r) k)), Polynomial.algebraMap_apply] }
      have hcomp : φ.comp (subst lam) = aeval ℓ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        change Polynomial.eval₂ _ (ℓ 0) (subst lam (X i)) = aeval ℓ (X i)
        unfold subst
        rw [aeval_X, aeval_X]
        unfold substFun
        refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · simp [hl, Algebra.smul_def]
      have := DFunLike.congr_fun hcomp F
      rw [h] at this
      exact this
    rw [this, mul_zero]

theorem _root_.solution [Infinite k] {R : Type*} [CommRing R] [Algebra k R] {r : ℕ}
    (ℓ : Fin (r + 1) → R) (F : MvPolynomial (Fin (r + 1)) k) (hF : F ≠ 0) (h : aeval ℓ F = 0) :
    ∃ lam : Fin r → k, IntOver k (fun i => ℓ i.succ - lam i • ℓ 0) (ℓ 0)  := by
  exact isint ℓ F hF h
