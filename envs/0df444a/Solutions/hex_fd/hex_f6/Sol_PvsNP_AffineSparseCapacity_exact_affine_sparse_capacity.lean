-- Prove2me | solution 1 for PvsNP.AffineSparseCapacity.exact_affine_sparse_capacity
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T12:46:50.823133+00:00
-- url     : https://prove2.me/submissions/3654ad7d-35f3-45d1-9ea3-ab79c81fbbef

import Mathlib

set_option autoImplicit false

namespace PvsNP.AffineSparseCapacityAux

abbrev Bits (X : Type) := X → ZMod 2

variable {X Y : Type} [Fintype X] [Fintype Y]

private def point {X : Type} [DecidableEq X] (x : X) : Bits X := Pi.single x 1

omit [Fintype Y] in
private theorem columns_span (L : Bits X →ₗ[ZMod 2] Bits Y) :
    Submodule.span (ZMod 2) (Set.range (fun x => L (Pi.basisFun (ZMod 2) X x))) = L.range := by
  classical
  rw [show Set.range (fun x => L (Pi.basisFun (ZMod 2) X x)) =
      (L : Bits X → Bits Y) '' Set.range (Pi.basisFun (ZMod 2) X)
      from Set.range_comp L (Pi.basisFun (ZMod 2) X), ← Submodule.map_span,
    (Pi.basisFun (ZMod 2) X).span_eq,Submodule.map_top]

omit [Fintype Y] in
private theorem kernel_bits {yes : Bits X → Prop} {accept : Bits Y → Prop} {B : ℕ}
    (L : Bits X →ₗ[ZMod 2] Bits Y) (offset : Bits Y) (zero : yes 0)
    (equiv : ∀ u, yes u ↔ accept (L u + offset))
    (capacity : Nat.card {u // yes u} ≤ 2^B) :
    Module.finrank (ZMod 2) L.ker ≤ B := by
  have offsetYes : accept offset := by simpa using (equiv 0).mp zero
  let shift (u : L.ker) : {v // yes v} :=
    ⟨u.val,(equiv u.val).mpr (by rw [LinearMap.mem_ker.mp u.prop,zero_add]; exact offsetYes)⟩
  have inj : Function.Injective shift := by
    intro x y eq
    apply Subtype.ext
    exact congrArg (fun z : {v : Bits X // yes v} => z.val) eq
  have measure := (Nat.card_le_card_of_injective shift inj).trans capacity
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod] at measure
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp measure

/-- An exact affine reduction between Boolean vector languages with bounded
YES populations must preserve a large family if every sparse vector is a
source YES instance. The map may have a nonzero kernel. -/
theorem exact_affine_sparse_capacity {yes : Bits X → Prop} {accept : Bits Y → Prop}
    (L : Bits X →ₗ[ZMod 2] Bits Y) (offset : Bits Y) (B C h : ℕ)
    (equiv : ∀ u, yes u ↔ accept (L u + offset))
    (sourceCapacity : Nat.card {u // yes u} ≤ 2^B)
    (targetCapacity : Nat.card {v // accept v} ≤ 2^C)
    (sparse : ∀ (u : Bits X) (points : List X), points.length ≤ h →
      (∀ p, u p ≠ 0 → p ∈ points) → yes u)
    (room : B+h ≤ Fintype.card X) :
    h ≤ C := by
  classical
  have zero : yes 0 := sparse 0 [] (Nat.zero_le _) (by simp)
  have ker := kernel_bits L offset zero equiv sourceCapacity
  have parts := L.finrank_range_add_finrank_ker
  have dim : Module.finrank (ZMod 2) (Bits X) = Fintype.card X :=
    Module.finrank_fintype_fun_eq_card _
  have enough : h ≤ Module.finrank (ZMod 2) L.range := by omega
  have existsBasis := Submodule.exists_fun_fin_finrank_span_eq (ZMod 2)
    (Set.range (fun x => L (Pi.basisFun (ZMod 2) X x)))
  rw [columns_span L] at existsBasis
  obtain ⟨basis,inside,_,independent⟩ := existsBasis
  have witness (i : Fin h) : ∃ x, L (point x) = basis (Fin.castLE enough i) := by
    obtain ⟨x,atPoint⟩ := inside (Fin.castLE enough i)
    exact ⟨x,by simpa only [point,Pi.basisFun_apply] using atPoint⟩
  choose address eq using witness
  have selected : LinearIndependent (ZMod 2) (fun i : Fin h => L (point (address i))) := by
    have families : (fun i : Fin h => L (point (address i))) = basis ∘ Fin.castLE enough :=
      funext eq
    rw [families]
    exact independent.comp _ (Fin.castLE_injective enough)
  let input (a : Fin h → ZMod 2) : Bits X := ∑ i, a i • point (address i)
  have source (a : Fin h → ZMod 2) : yes (input a) := by
    apply sparse (input a) (List.ofFn address) (by simp)
    intro p nonzero
    by_contra absent
    apply nonzero
    simp only [input,Finset.sum_apply,Pi.smul_apply,point]
    apply Finset.sum_eq_zero
    intro i _
    have unequal : p ≠ address i := by
      intro same
      exact absent (List.mem_ofFn.mpr ⟨i,same.symm⟩)
    simp [Pi.single_eq_of_ne unequal]
  let emit (a : Fin h → ZMod 2) : {v // accept v} :=
    ⟨L (input a)+offset,(equiv (input a)).mp (source a)⟩
  have inj : Function.Injective emit := by
    intro a b same
    have values : L (input a)+offset = L (input b)+offset := congrArg Subtype.val same
    have e := add_right_cancel values
    simp only [input,map_sum,map_smul] at e
    exact funext (selected.eq_coords_of_eq e)
  have count := (Nat.card_le_card_of_injective emit inj).trans targetCapacity
  rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod] at count
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp count

end PvsNP.AffineSparseCapacityAux

theorem solution {X Y : Type} [Fintype X] [Fintype Y] {yes : (X → ZMod 2) → Prop} {accept : (Y → ZMod 2) → Prop}
    (L : (X → ZMod 2) →ₗ[ZMod 2] (Y → ZMod 2)) (offset : (Y → ZMod 2)) (B C h : ℕ)
    (equiv : ∀ u, yes u ↔ accept (L u + offset))
    (sourceCapacity : Nat.card {u // yes u} ≤ 2^B)
    (targetCapacity : Nat.card {v // accept v} ≤ 2^C)
    (sparse : ∀ (u : (X → ZMod 2)) (points : List X), points.length ≤ h →
      (∀ p, u p ≠ 0 → p ∈ points) → yes u)
    (room : B+h ≤ Fintype.card X) :
    h ≤ C :=
  PvsNP.AffineSparseCapacityAux.exact_affine_sparse_capacity L offset B C h equiv
    sourceCapacity targetCapacity sparse room
