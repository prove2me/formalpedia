-- Prove2me | solution 1 for P06_AffineNormOptimalDegreeCertificate
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T16:56:39.800544+00:00
-- url     : https://prove2.me/submissions/404be792-c193-46ea-9f6d-e2c80b27f1ee

import Definitions.hex_84.hex_4d.Def_P06_AffineNormOptimalCertificateModel
import Theorems.hex_8a.hex_18.Thm_P06BooleanVanishingOptimalDegree
import Theorems.hex_76.hex_90.Thm_P06_AffineNormBooleanCoefficientCounterexample
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases


set_option autoImplicit false

noncomputable section

namespace P06AffineDescent

open P06AffineCoefficient

variable {E : Type} [Field E] [Finite E] [Algebra (ZMod 2) E]

/-- Frobenius rotates the rows of the conjugate-basis matrix and therefore
fixes the entire affine product, not only its determinant. -/
theorem affineNorm_fixed_by_frobenius {n : Nat}
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    MvPolynomial.map (FiniteField.frobeniusAlgHom (ZMod 2) E).toRingHom
      (affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))) =
    affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val)) := by
  let F : E →ₐ[ZMod 2] E := FiniteField.frobeniusAlgHom (ZMod 2) E
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
    Matrix.of fun i j => (b j) ^ (2 ^ i.val)
  have hdim : Module.finrank (ZMod 2) E = n + 1 := by
    simpa using Module.finrank_eq_card_basis b
  have horder : orderOf F = n + 1 := by
    simpa [F, hdim] using FiniteField.orderOf_frobeniusAlgHom (ZMod 2) E
  have hpow : F ^ (n + 1) = 1 := by
    simpa only [horder] using pow_orderOf_eq_one F
  have hcycle (x : E) : x ^ (2 ^ (n + 1)) = x := by
    have h := DFunLike.congr_fun hpow x
    simpa only [F, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate,
      ZMod.card, AlgHom.one_apply] using h
  have happly (x : E) : F x = x ^ 2 := by
    simp only [F, FiniteField.coe_frobeniusAlgHom, ZMod.card]
  have hstep (x : E) (k : Nat) : (x ^ (2 ^ k)) ^ 2 = x ^ (2 ^ (k + 1)) := by
    rw [pow_succ (2 : Nat) k, pow_mul]
  have hmatrix : F.toRingHom.mapMatrix A = A.submatrix (finRotate (n + 1)) id := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
      id_eq, A, Matrix.of_apply]
    change F ((b j) ^ (2 ^ i.val)) =
      (b j) ^ (2 ^ ((finRotate (n + 1)) i).val)
    rw [happly]
    rcases i with ⟨i, hi⟩
    by_cases hl : i < n
    · have hr : finRotate (n + 1) ⟨i, hi⟩ = ⟨i + 1, by omega⟩ := by
        simpa using finRotate_of_lt hl
      rw [hr]
      exact hstep (b j) i
    · have heq : i = n := by omega
      subst i
      rw [finRotate_last']
      simpa only [Nat.pow_zero, pow_one] using (hstep (b j) n).trans (hcycle (b j))
  have hentry (i j : Fin (n + 1)) : F (A i j) = A (finRotate (n + 1) i) j := by
    have h := congrFun (congrFun hmatrix i) j
    exact h
  have hv (j : Fin (n + 1)) :
      MvPolynomial.map F.toRingHom (affineVariable (R := E) j) = affineVariable j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [affineVariable]
    · simp [affineVariable]
  change MvPolynomial.map F.toRingHom (affineProduct A) = affineProduct A
  unfold affineProduct
  simp only [map_prod, map_sum, map_mul, MvPolynomial.map_C, hv]
  calc
    (∏ i : Fin (n + 1), ∑ j : Fin (n + 1),
        MvPolynomial.C (F.toRingHom (A i j)) * affineVariable j) =
      ∏ i : Fin (n + 1), ∑ j : Fin (n + 1),
        MvPolynomial.C (A (finRotate (n + 1) i) j) * affineVariable j := by
          apply Finset.prod_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          change MvPolynomial.C (F (A i j)) * affineVariable j =
            MvPolynomial.C (A (finRotate (n + 1) i) j) * affineVariable j
          rw [hentry]
    _ = ∏ i : Fin (n + 1), ∑ j : Fin (n + 1),
        MvPolynomial.C (A i j) * affineVariable j :=
      Equiv.prod_comp (finRotate (n + 1))
        (fun i : Fin (n + 1) =>
          (∑ j : Fin (n + 1), MvPolynomial.C (A i j) * affineVariable j : APoly (R := E) n))

/-- Every coefficient of the norm polynomial is the image of zero or one. -/
theorem affineNorm_coeff_zero_or_one {n : Nat}
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) (m : Fin n →₀ Nat) :
    MvPolynomial.coeff m
        (affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))) = 0 ∨
    MvPolynomial.coeff m
        (affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))) = 1 := by
  let P := affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))
  let F : E →ₐ[ZMod 2] E := FiniteField.frobeniusAlgHom (ZMod 2) E
  have hfix : MvPolynomial.map F.toRingHom P = P := affineNorm_fixed_by_frobenius b
  have h := congrArg (MvPolynomial.coeff m) hfix
  rw [MvPolynomial.coeff_map] at h
  change (FiniteField.frobeniusAlgHom (ZMod 2) E) (MvPolynomial.coeff m P) =
    MvPolynomial.coeff m P at h
  have hfixed : (MvPolynomial.coeff m P) ^ 2 = MvPolynomial.coeff m P := by
    simpa only [FiniteField.coe_frobeniusAlgHom, ZMod.card] using h
  by_cases hz : MvPolynomial.coeff m P = 0
  · exact Or.inl hz
  · apply Or.inr
    apply mul_left_cancel₀ hz
    simpa [pow_two] using hfixed

/-- Consequently there exists a polynomial over F₂ whose scalar extension
is the entire norm polynomial. No compact construction bound is asserted. -/
theorem affineNorm_descends_to_F2 {n : Nat}
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    ∃ q : MvPolynomial (Fin n) (ZMod 2),
      MvPolynomial.map (algebraMap (ZMod 2) E) q =
        affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val)) := by
  classical
  let P := affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))
  have himage (m : Fin n →₀ Nat) :
      ∃ x : ZMod 2, algebraMap (ZMod 2) E x = MvPolynomial.coeff m P := by
    rcases affineNorm_coeff_zero_or_one b m with hz | ho
    · exact ⟨0, by simpa using hz.symm⟩
    · exact ⟨1, by simpa using ho.symm⟩
  let q : MvPolynomial (Fin n) (ZMod 2) :=
    ∑ m ∈ P.support, MvPolynomial.monomial m (Classical.choose (himage m))
  refine ⟨q, ?_⟩
  calc
    MvPolynomial.map (algebraMap (ZMod 2) E) q =
        ∑ m ∈ P.support, MvPolynomial.monomial m (MvPolynomial.coeff m P) := by
      dsimp [q]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [MvPolynomial.map_monomial, Classical.choose_spec (himage m)]
    _ = P := P.as_sum.symm


end P06AffineDescent


set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace P06NormDegreeUpper

open P06AffineCoefficient
open Definitions.Def_P06BooleanLift

/-- A monomial of degree at most `n+1` has Boolean support cost at most `n`.
The saving comes from the fact that at most `n` coordinates can be positive. -/
theorem supportCost_le_of_totalDegree_bound {n : Nat} (e : Fin n →₀ Nat)
    (he : e.sum (fun _ x => x) ≤ n + 1) :
    Definitions.Def_P06BooleanLift.supportCost e ≤ n := by
  classical
  have hcoord (i : Fin n) : 2 * ((e i + 1) / 2) ≤ e i + 1 := by omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
  have hsumE : (∑ i : Fin n, e i) = e.sum (fun _ x => x) := by
    rw [e.sum_fintype (fun _ x => x) (fun _ => rfl)]
  have hcost :
      2 * Definitions.Def_P06BooleanLift.supportCost e ≤ (∑ i : Fin n, e i) + n := by
    unfold Definitions.Def_P06BooleanLift.supportCost
    calc
      2 * (∑ i : Fin n, (e i + 1) / 2) =
          ∑ i : Fin n, 2 * ((e i + 1) / 2) := by rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin n, (e i + 1) := hsum
      _ = (∑ i : Fin n, e i) + n := by
        rw [Finset.sum_add_distrib]
        simp
  omega

private theorem affineVariable_totalDegree_le_one {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    (j : Fin (n + 1)) :
    (P06AffineCoefficient.affineVariable (R := R) j).totalDegree ≤ 1 := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [P06AffineCoefficient.affineVariable]
  · simp [P06AffineCoefficient.affineVariable]

private theorem affineRow_totalDegree_le_one {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin (n + 1)) :
    (∑ j : Fin (n + 1),
      MvPolynomial.C (A i j) * P06AffineCoefficient.affineVariable (R := R) j).totalDegree ≤ 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  calc
    (MvPolynomial.C (A i j) * P06AffineCoefficient.affineVariable (R := R) j).totalDegree ≤
      (MvPolynomial.C (A i j)).totalDegree +
        (P06AffineCoefficient.affineVariable (R := R) j).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 1 := by
      simp only [MvPolynomial.totalDegree_C, zero_add]
      exact affineVariable_totalDegree_le_one (R := R) j

/-- The product of the `n+1` affine-linear rows has total degree at most `n+1`. -/
theorem affineProduct_totalDegree_le {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (P06AffineCoefficient.affineProduct A).totalDegree ≤ n + 1 := by
  unfold P06AffineCoefficient.affineProduct
  calc
    (∏ i : Fin (n + 1),
      (∑ j : Fin (n + 1),
        MvPolynomial.C (A i j) * P06AffineCoefficient.affineVariable (R := R) j)).totalDegree ≤
      ∑ i : Fin (n + 1),
        (∑ j : Fin (n + 1),
          MvPolynomial.C (A i j) * P06AffineCoefficient.affineVariable (R := R) j).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _i : Fin (n + 1), 1 := by
      apply Finset.sum_le_sum
      intro i hi
      exact affineRow_totalDegree_le_one A i
    _ = n + 1 := by simp

/-- Mapping coefficients cannot increase total degree. -/
theorem totalDegree_map_le {R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {α : Type} (q : MvPolynomial α R) :
    (MvPolynomial.map f q).totalDegree ≤ q.totalDegree := by
  classical
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro e he
  have hcoeffMap : MvPolynomial.coeff e (MvPolynomial.map f q) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp he
  have hcoeff : MvPolynomial.coeff e q ≠ 0 := by
    intro hzero
    apply hcoeffMap
    rw [MvPolynomial.coeff_map, hzero]
    exact map_zero _
  exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)

/-- Injective coefficient maps preserve total degree, while arbitrary maps
can only lower it. -/
theorem totalDegree_map_eq_of_injective {R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (hf : Function.Injective f) {α : Type}
    (q : MvPolynomial α R) :
    (MvPolynomial.map f q).totalDegree = q.totalDegree := by
  apply le_antisymm
  · exact totalDegree_map_le f q
  · classical
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro e he
    have hcoeff : MvPolynomial.coeff e (MvPolynomial.map f q) ≠ 0 := by
      rw [MvPolynomial.coeff_map]
      intro hzero
      apply (MvPolynomial.mem_support_iff.mp he)
      apply hf
      simpa using hzero
    exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)

/-- Any injective coefficient map transfers a total-degree upper bound back. -/
theorem descended_totalDegree_le {R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (hf : Function.Injective f) {n : Nat}
    (q : MvPolynomial (Fin n) R) (P : MvPolynomial (Fin n) S)
    (hmap : MvPolynomial.map f q = P) (hP : P.totalDegree ≤ n + 1) :
    q.totalDegree ≤ n + 1 := by
  have hdeg := totalDegree_map_eq_of_injective f hf q
  rw [hmap] at hdeg
  calc
    q.totalDegree = P.totalDegree := hdeg.symm
    _ ≤ n + 1 := hP

/-- Subtracting one does not increase total degree. -/
theorem sub_one_totalDegree_le {n : Nat} (q : MvPolynomial (Fin n) (ZMod 2)) :
    (q - 1).totalDegree ≤ q.totalDegree := by
  calc
    (q - 1).totalDegree ≤ max q.totalDegree (1 : MvPolynomial (Fin n) (ZMod 2)).totalDegree :=
      MvPolynomial.totalDegree_sub _ _
    _ = q.totalDegree := by simp

/-- Under the coefficient descent equality, the polynomial `q-1` has Boolean
certificate degree at most `n`; this uses only the affine-product degree bound. -/
theorem booleanDegree_sub_one_le_of_descent {E : Type} [Field E]
    [Algebra (ZMod 2) E] {n : Nat}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) E)
    (q : MvPolynomial (Fin n) (ZMod 2))
    (hmap : MvPolynomial.map (algebraMap (ZMod 2) E) q =
      P06AffineCoefficient.affineProduct A) :
    Definitions.Def_P06BooleanLift.BooleanDegree (q - 1) ≤ n := by
  have hinj : Function.Injective (algebraMap (ZMod 2) E) :=
    (algebraMap (ZMod 2) E).injective
  have hqdeg : q.totalDegree ≤ n + 1 :=
    descended_totalDegree_le (algebraMap (ZMod 2) E) hinj q
      (P06AffineCoefficient.affineProduct A) hmap
      (affineProduct_totalDegree_le A)
  have hpdeg : (q - 1).totalDegree ≤ n + 1 :=
    (sub_one_totalDegree_le q).trans hqdeg
  unfold Definitions.Def_P06BooleanLift.BooleanDegree
  apply Finset.sup_le
  intro e he
  have hmondeg := MvPolynomial.le_totalDegree he
  have hsum : e.sum (fun _ x => x) ≤ n + 1 := by omega
  exact supportCost_le_of_totalDegree_bound e hsum

/-- The certificate-degree bound for the actual affine norm, conditional only
on the already-proved coefficient descent equality. -/
theorem affineNorm_booleanDegree_sub_one_le {E : Type} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {n : Nat}
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E)
    (q : MvPolynomial (Fin n) (ZMod 2))
    (hmap : MvPolynomial.map (algebraMap (ZMod 2) E) q =
      P06AffineCoefficient.affineProduct
        (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))) :
    Definitions.Def_P06BooleanLift.BooleanDegree (q - 1) ≤ n := by
  exact booleanDegree_sub_one_le_of_descent
    (A := Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val)) q hmap

/-- Descent supplies a polynomial whose `q-1` Boolean certificate degree is
at most `n`. This states a degree bound, not a circuit-size bound. -/
theorem affineNorm_exists_descent_with_booleanDegree_bound
    {E : Type} [Field E] [Finite E] {n : Nat}
    [Algebra (ZMod 2) E]
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    ∃ q : MvPolynomial (Fin n) (ZMod 2),
      MvPolynomial.map (algebraMap (ZMod 2) E) q =
        P06AffineCoefficient.affineProduct
          (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val)) ∧
      Definitions.Def_P06BooleanLift.BooleanDegree (q - 1) ≤ n := by
  obtain ⟨q, hq⟩ := P06AffineDescent.affineNorm_descends_to_F2 b
  exact ⟨q, hq, affineNorm_booleanDegree_sub_one_le b q hq⟩

/-- Boundary instance: `n=1`, total exponent at most two. -/
theorem supportCost_boundary_one (e : Fin 1 →₀ Nat)
    (he : e.sum (fun _ x => x) ≤ 2) :
    Definitions.Def_P06BooleanLift.supportCost e ≤ 1 :=
  supportCost_le_of_totalDegree_bound e (by simpa using he)

/-- Boundary instance: `n=2`, total exponent at most three. -/
theorem supportCost_boundary_two (e : Fin 2 →₀ Nat)
    (he : e.sum (fun _ x => x) ≤ 3) :
    Definitions.Def_P06BooleanLift.supportCost e ≤ 2 :=
  supportCost_le_of_totalDegree_bound e (by simpa using he)

/-- The corresponding affine-product degree bound at `n=1`. -/
theorem affineProduct_totalDegree_boundary_one
    (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    (P06AffineCoefficient.affineProduct A).totalDegree ≤ 2 :=
  affineProduct_totalDegree_le A

/-- The corresponding affine-product degree bound at `n=2`. -/
theorem affineProduct_totalDegree_boundary_two
    (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    (P06AffineCoefficient.affineProduct A).totalDegree ≤ 3 :=
  affineProduct_totalDegree_le A


end P06NormDegreeUpper


set_option autoImplicit false

noncomputable section

namespace P06NormCertificateBridge

open P06AffineCoefficient P06AffineDescent P06AffineBoolean P06SquarefreeCoefficient Definitions.Def_P06BooleanLift

variable {E : Type} [Field E] [Finite E] [Algebra (ZMod 2) E]

/-- The affine Frobenius norm polynomial associated to a binary basis. -/
def normPolynomial {n : Nat} (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    MvPolynomial (Fin n) E :=
  affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))

theorem norm_representative_full_coefficient {n : Nat}
    (hn : 0 < n) (b : Module.Basis (Fin (n + 1)) (ZMod 2) E)
    (q : MvPolynomial (Fin n) (ZMod 2))
    (hq : MvPolynomial.map (algebraMap (ZMod 2) E) q = normPolynomial b) :
    MvPolynomial.coeff (fullMultiIndex n) (q - 1) = 1 := by
  have hcoeff_q : MvPolynomial.coeff (fullMultiIndex n) q = 1 := by
    apply (algebraMap (ZMod 2) E).injective
    have h := congrArg (MvPolynomial.coeff (fullMultiIndex n)) hq
    rw [MvPolynomial.coeff_map] at h
    have hpublic := (P06_AffineNormBooleanCoefficientCounterexample hn b).1
    change MvPolynomial.coeff (fullMultiIndex n)
      (affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))) = 1 at hpublic
    rw [show normPolynomial b =
        affineProduct (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val)) from rfl,
      hpublic] at h
    simpa using h
  have hindex : fullMultiIndex n ≠ 0 := by
    intro h
    have hz := congrArg (fun e : Fin n →₀ Nat => e ⟨0, hn⟩) h
    simpa [fullMultiIndex] using hz
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one,
    if_neg (Ne.symm hindex), hcoeff_q]
  simp

/-- A nonzero full-squarefree coefficient forces certificate weight at least
the number of variables; this is not Boolean-function degree. -/
theorem norm_representative_certificate_weight_lower {n : Nat}
    (hn : 0 < n) (b : Module.Basis (Fin (n + 1)) (ZMod 2) E)
    (q : MvPolynomial (Fin n) (ZMod 2))
    (hq : MvPolynomial.map (algebraMap (ZMod 2) E) q = normPolynomial b) :
    n ≤ Definitions.Def_P06BooleanLift.BooleanDegree (q - 1) := by
  have hcoeff := norm_representative_full_coefficient hn b q hq
  have hmem : fullMultiIndex n ∈ (q - 1).support := by
    apply MvPolynomial.mem_support_iff.mpr
    rw [hcoeff]
    exact one_ne_zero
  have hsup : Definitions.Def_P06BooleanLift.supportCost (fullMultiIndex n) ≤
      (q - 1).support.sup Definitions.Def_P06BooleanLift.supportCost := Finset.le_sup hmem
  have hcost : Definitions.Def_P06BooleanLift.supportCost (fullMultiIndex n) = n := by
    simp [Definitions.Def_P06BooleanLift.supportCost, fullMultiIndex]
  change n ≤ (q - 1).support.sup Definitions.Def_P06BooleanLift.supportCost
  simpa only [hcost] using hsup

/-- Every F₂ polynomial representative descending from the norm has the
canonical optimal-degree certificate after subtracting one. -/
theorem norm_representative_has_optimal_certificate {n : Nat}
    (hn : 0 < n) (b : Module.Basis (Fin (n + 1)) (ZMod 2) E)
    (q : MvPolynomial (Fin n) (ZMod 2))
    (hq : MvPolynomial.map (algebraMap (ZMod 2) E) q = normPolynomial b) :
    let p : MvPolynomial (Fin n) (ZMod 2) := q - 1
    p ≠ 0 ∧ VanishesOnBooleanPoints p ∧
      MinimumCertificateDegree p := by
  classical
  dsimp [normPolynomial] at hq
  let p : MvPolynomial (Fin n) (ZMod 2) := q - 1
  have hvan : VanishesOnBooleanPoints p := by
    intro a
    let ab : Fin n → Bool := fun i => if a i = 1 then true else false
    have hsmall (z : ZMod 2) : z = 0 ∨ z = 1 := by
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hbool : ∀ i, a i = if ab i then 1 else 0 := by
      intro i
      have hh := hsmall (a i)
      rcases hh with h | h
      · simp [ab, h]
      · simp [ab, h]
    have hpoint : (fun i => algebraMap (ZMod 2) E (a i)) =
        P06AffineBoolean.boolValue (E := E) ab := by
      funext i
      rw [hbool i]
      cases hab : ab i <;> simp [hab, P06AffineBoolean.boolValue]
    have heval : MvPolynomial.eval (fun i => algebraMap (ZMod 2) E (a i))
        (MvPolynomial.map (algebraMap (ZMod 2) E) q) = 1 := by
      rw [hq, hpoint]
      have hpublic := (P06_AffineNormBooleanCoefficientCounterexample hn b).2.1 ab
      simpa [P06AffineBoolean.normPolynomial] using hpublic
    have hmap_eval : MvPolynomial.eval (fun i => algebraMap (ZMod 2) E (a i))
        (MvPolynomial.map (algebraMap (ZMod 2) E) q) =
        algebraMap (ZMod 2) E (MvPolynomial.eval a q) := by
      rw [MvPolynomial.eval_map]
      exact (MvPolynomial.eval₂_comp (algebraMap (ZMod 2) E) a q).symm
    have heval' : algebraMap (ZMod 2) E (MvPolynomial.eval a q) =
        algebraMap (ZMod 2) E 1 := by
      rw [← hmap_eval]
      exact heval.trans (by simp)
    have hinj := (algebraMap (ZMod 2) E).injective heval'
    simpa [p, hinj]
  have hpcoeff : MvPolynomial.coeff (fullMultiIndex n) p = 1 :=
    norm_representative_full_coefficient hn b q hq
  have hp0 : p ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.coeff (fullMultiIndex n)) h
    simp [hpcoeff] at this
  have hmin := P06BooleanVanishingOptimalDegree p hp0 hvan
  exact ⟨hp0, hvan, hmin⟩


end P06NormCertificateBridge


set_option autoImplicit false

noncomputable section

namespace P06NormExactDegree

open P06NormCertificateBridge Definitions.Def_P06BooleanLift

/-- After descent to F₂, the Boolean-vanishing affine norm minus one has an
optimal Boolean-slot certificate of total degree exactly n. This is an
existence and degree theorem, not a compact-circuit construction. -/
theorem affineNorm_exact_optimal_certificate {E : Type} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {n : Nat} (hn : 0 < n)
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    ∃ q : MvPolynomial (Fin n) (ZMod 2),
      MvPolynomial.map (algebraMap (ZMod 2) E) q = normPolynomial b ∧
      let p : MvPolynomial (Fin n) (ZMod 2) := q - 1
      p ≠ 0 ∧ VanishesOnBooleanPoints p ∧
      (∃ S : MvPolynomial (SourceVars n) (ZMod 2),
        IsCertificate p S ∧ S.totalDegree = n) ∧
      (∀ T : MvPolynomial (SourceVars n) (ZMod 2),
        IsCertificate p T → n ≤ T.totalDegree) := by
  obtain ⟨q, hq⟩ := P06AffineDescent.affineNorm_descends_to_F2 b
  have hq' : MvPolynomial.map (algebraMap (ZMod 2) E) q = normPolynomial b := hq
  have hlow := norm_representative_certificate_weight_lower hn b q hq'
  have hhigh := P06NormDegreeUpper.affineNorm_booleanDegree_sub_one_le b q hq
  have heq : BooleanDegree (q - 1) = n := le_antisymm hhigh hlow
  obtain ⟨hp0, hpvan, hmin⟩ := norm_representative_has_optimal_certificate hn b q hq'
  rcases hmin with ⟨⟨S, hcert, hdeg⟩, hlower⟩
  refine ⟨q, hq', hp0, hpvan, ⟨S, hcert, ?_⟩, ?_⟩
  · simpa [heq] using hdeg
  · intro T hT
    simpa [heq] using hlower T hT


end P06NormExactDegree

theorem solution
    {E : Type} [Field E] [Finite E] [Algebra (ZMod 2) E] {n : Nat} (hn : 0 < n)
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    ∃ q : MvPolynomial (Fin n) (ZMod 2),
      MvPolynomial.map (algebraMap (ZMod 2) E) q = P06AffineBoolean.normPolynomial b ∧
      let p : MvPolynomial (Fin n) (ZMod 2) := q - 1
      p ≠ 0 ∧ Definitions.Def_P06BooleanLift.VanishesOnBooleanPoints p ∧
      (∃ S : MvPolynomial (Definitions.Def_P06BooleanLift.SourceVars n) (ZMod 2),
        Definitions.Def_P06BooleanLift.IsCertificate p S ∧ S.totalDegree = n) ∧
      (∀ T : MvPolynomial (Definitions.Def_P06BooleanLift.SourceVars n) (ZMod 2),
        Definitions.Def_P06BooleanLift.IsCertificate p T → n ≤ T.totalDegree)  := by
  simpa [P06NormCertificateBridge.normPolynomial, P06AffineBoolean.normPolynomial] using
    P06NormExactDegree.affineNorm_exact_optimal_certificate hn b

#print axioms solution
