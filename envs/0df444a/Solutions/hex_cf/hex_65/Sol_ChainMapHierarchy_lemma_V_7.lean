-- Prove2me | solution 1 for ChainMapHierarchy.lemma_V_7
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:51:35.543038+00:00
-- url     : https://prove2.me/submissions/08215313-0381-4af8-ba9b-ec6247c733fe

import Mathlib
import Definitions.hex_0c.hex_4f.Def_ChainMapHierarchy_CupProduct

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open ChainMapHierarchy.BasedComplex

namespace P2M_cf651112

/-- The legs of a basis element of the tensor power. -/
def tup (C : F2Complex) (n : ℕ) (x : (tensorPow C n).ι) : Fin (n + 1) → C.ι :=
  tensorTupleOf n (fun _ => C) x

/-- The boundary matrix of the tensor power, as a plain function. -/
def bdT (C : F2Complex) (n : ℕ) : (tensorPow C n).ι → (tensorPow C n).ι → ZMod 2 :=
  (tensorPow C n).bd

/-- The basis of `C^{⊗(n+2)}` is the product of the basis of `C^{⊗(n+1)}` and that of `C`. -/
def pe (C : F2Complex) (n : ℕ) : (tensorPow C (n + 1)).ι ≃ (tensorPow C n).ι × C.ι :=
  Equiv.refl _

lemma tup_zero (C : F2Complex) (x : (tensorPow C 0).ι) : tup C 0 x = fun _ => x := by
  funext j
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  rfl

lemma tup_pe (C : F2Complex) (n : ℕ) (p : (tensorPow C n).ι × C.ι) :
    tup C (n + 1) ((pe C n).symm p) = Fin.snoc (α := fun _ => C.ι) (tup C n p.1) p.2 := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    show Fin.lastCases (motive := fun _ => C.ι) p.2 _ (Fin.last (n + 1)) = p.2
    rw [Fin.lastCases_last]
  | cast i =>
    simp only [Fin.snoc_castSucc]
    show Fin.lastCases (motive := fun _ => C.ι) p.2 _ (Fin.castSucc i) = _
    rw [Fin.lastCases_castSucc]
    rfl

lemma deg_pe (C : F2Complex) (n : ℕ) (p : (tensorPow C n).ι × C.ι) :
    (tensorPow C (n + 1)).deg ((pe C n).symm p) = (tensorPow C n).deg p.1 + C.deg p.2 := rfl

lemma bdT_pe (C : F2Complex) (n : ℕ) (q p : (tensorPow C n).ι × C.ι) :
    bdT C (n + 1) ((pe C n).symm q) ((pe C n).symm p) =
      (if q.2 = p.2 then bdT C n q.1 p.1 else 0) +
        (if q.1 = p.1 then C.bd q.2 p.2 else 0) := rfl

lemma deg_tensorPow (C : F2Complex) (n : ℕ) (x : (tensorPow C n).ι) :
    (tensorPow C n).deg x = ∑ j, C.deg (tup C n x j) := by
  induction n with
  | zero =>
    rw [tup_zero]
    simp
    rfl
  | succ n ih =>
    rw [show x = (pe C n).symm (pe C n x) from ((pe C n).symm_apply_apply x).symm]
    generalize pe C n x = p
    rw [tup_pe, Fin.sum_univ_castSucc, deg_pe]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [← ih]

lemma bd_sum (C : F2Complex) (n : ℕ) (y : (tensorPow C n).ι)
    (F : (Fin (n + 1) → C.ι) → ZMod 2) :
    ∑ x, bdT C n y x * F (tup C n x) =
      ∑ k, ∑ z, C.bd (tup C n y k) z * F (Function.update (tup C n y) k z) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_one]
    change ∑ x : C.ι, C.bd y x * F (tup C 0 x) =
      ∑ z : C.ι, C.bd y z * F (Function.update (tup C 0 y) 0 z)
    refine Finset.sum_congr rfl (fun z _ => ?_)
    congr 2
    funext j
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    show z = _
    exact (Function.update_self (f := fun _ : Fin (0 + 1) => (y : C.ι)) 0 z).symm
  | succ n ih =>
    rw [show y = (pe C n).symm (pe C n y) from ((pe C n).symm_apply_apply y).symm]
    generalize pe C n y = q
    rw [← Equiv.sum_comp (pe C n).symm]
    simp only [bdT_pe, tup_pe]
    rw [Fintype.sum_prod_type]
    simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    congr 1
    · -- terms moving the first `n+1` legs
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [ih q.1 (fun t => F (Fin.snoc (α := fun _ => C.ι) t q.2))]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun z _ => ?_))
      rw [Fin.snoc_update]
    · -- terms moving the last leg
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Fin.update_snoc_last]

lemma nestCup_slot_linear (C : F2Complex) (P : CochainProduct C) (n : ℕ) :
    ∀ (a : Fin (n + 1) → C.ι → ZMod 2) (k : Fin (n + 1)),
      ∃ L : (C.ι → ZMod 2) →ₗ[ZMod 2] (C.ι → ZMod 2),
        ∀ v, L v = nestCup P n (Function.update a k v) := by
  induction n with
  | zero =>
    intro a k
    refine ⟨LinearMap.id, fun v => ?_⟩
    obtain rfl : k = 0 := Fin.fin_one_eq_zero k
    simp [nestCup]
  | succ n ih =>
    intro a k
    induction k using Fin.cases with
    | zero =>
      refine ⟨P.mul.flip (nestCup P n (Fin.tail a)), fun v => ?_⟩
      simp [nestCup, Fin.tail_update_zero]
    | succ i =>
      obtain ⟨L, hL⟩ := ih (Fin.tail a) i
      refine ⟨(P.mul (a 0)).comp L, fun v => ?_⟩
      simp only [nestCup, LinearMap.comp_apply, hL, Fin.tail_update_succ]
      rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]

lemma sum_deg_update (C : F2Complex) (n : ℕ) (t : Fin (n + 1) → C.ι) (k : Fin (n + 1))
    (z : C.ι) :
    ∑ j, C.deg (Function.update t k z j) + C.deg (t k) = ∑ j, C.deg (t j) + C.deg z := by
  have h1 : ∀ j, C.deg (Function.update t k z j) =
      Function.update (fun j => C.deg (t j)) k (C.deg z) j :=
    fun j => Function.apply_update (fun _ => C.deg) t k z j
  simp only [h1]
  rw [Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase Finset.univ (fun j => C.deg (t j)) (Finset.mem_univ k)]
  ring

lemma cobd_basisVec (C : F2Complex) (u : C.ι) :
    C.cobdMap (C.basisVec u) = ∑ z, C.bd u z • C.basisVec z := by
  funext w
  simp [BasedComplex.cobdMap, BasedComplex.basisVec, Finset.sum_apply, Pi.single_apply]

lemma basisVec_mem (C : F2Complex) (x : C.ι) : C.basisVec x ∈ C.degSubmodule (C.deg x) := by
  intro y hy
  have hne : y ≠ x := fun h => hy (h ▸ rfl)
  simp [BasedComplex.basisVec, Pi.single_eq_of_ne hne]

end P2M_cf651112

open P2M_cf651112

theorem solution (C : F2Complex) (hC : C.IsChainComplex) (P : CochainProduct C) (n : ℕ)
    (M : C.ι → ZMod 2) (hM : M ∈ C.cycles ((n : ℤ) + 1)) (hIL : IntegratedLeibniz P n M) :
    invariantTensor P n M ∈ (tensorPow C n).cycles ((n : ℤ) + 1) := by
  -- the pairing with `M` as a linear form
  let φ : (C.ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun a => C.pair a M
      map_add' := fun a b => by
        simp [BasedComplex.pair, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp [BasedComplex.pair, Finset.mul_sum, mul_assoc] }
  have hφ : ∀ a, φ a = C.pair a M := fun a => rfl
  -- the invariant tensor as a function of the legs
  let F : (Fin (n + 1) → C.ι) → ZMod 2 := fun t =>
    if ∑ j, C.deg (t j) = (n : ℤ) + 1 then invariant P n (fun j => C.basisVec (t j)) M else 0
  have hI : ∀ x, invariantTensor P n M x = F (tup C n x) := fun x => rfl
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [hI]
    show (if ∑ j, C.deg (tup C n x j) = (n : ℤ) + 1 then _ else 0) = 0
    rw [if_neg]
    rwa [← deg_tensorPow]
  · show (tensorPow C n).bdMap (invariantTensor P n M) = 0
    funext y
    show (∑ x, bdT C n y x * invariantTensor P n M x) = 0
    simp only [hI]
    rw [bd_sum]
    set t := tup C n y with ht
    let A : Fin (n + 1) → C.ι → ZMod 2 := fun j => C.basisVec (t j)
    by_cases hdeg : ∑ j, C.deg (t j) = (n : ℤ)
    · have key : ∀ k z, C.bd (t k) z * F (Function.update t k z) =
          C.bd (t k) z * φ (nestCup P n (Function.update A k (C.basisVec z))) := by
        intro k z
        by_cases hb : C.bd (t k) z = 0
        · simp [hb]
        · have hz : C.deg (t k) + 1 = C.deg z := hC.1 _ _ hb
          congr 1
          show (if ∑ j, C.deg (Function.update t k z j) = (n : ℤ) + 1 then _ else 0) = _
          rw [if_pos]
          · rw [hφ, invariant]
            congr 2
            funext j
            exact Function.apply_update (fun _ => C.basisVec) t k z j
          · have := sum_deg_update C n t k z
            linarith
      simp only [key]
      have key2 : ∀ k, ∑ z, C.bd (t k) z * φ (nestCup P n (Function.update A k (C.basisVec z))) =
          invariant P n (Function.update A k (C.cobdMap (A k))) M := by
        intro k
        obtain ⟨L, hL⟩ := nestCup_slot_linear C P n A k
        simp only [← hL]
        rw [invariant, ← hφ, ← hL]
        show _ = φ (L (C.cobdMap (C.basisVec (t k))))
        rw [cobd_basisVec, map_sum, map_sum]
        simp [map_smul, smul_eq_mul]
      simp only [key2]
      exact hIL (fun j => C.deg (t j)) A (fun j => basisVec_mem C (t j)) hdeg
    · apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro z _
      by_cases hb : C.bd (t k) z = 0
      · simp [hb]
      · have hz : C.deg (t k) + 1 = C.deg z := hC.1 _ _ hb
        show C.bd (t k) z *
          (if ∑ j, C.deg (Function.update t k z j) = (n : ℤ) + 1 then _ else 0) = 0
        rw [if_neg, mul_zero]
        intro hcon
        have := sum_deg_update C n t k z
        apply hdeg
        linarith
