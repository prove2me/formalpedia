-- Prove2me | solution 1 for PvsNP.SaturatedAffineCertificate.protected_affine_certificate_query_floor
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T07:12:11.518053+00:00
-- url     : https://prove2.me/submissions/d626a369-8543-4c82-9032-3abba1550ed1

import Mathlib

set_option autoImplicit false

namespace SaturatedSummaryProof

private theorem binary_double_zero : ∀ value : ZMod 2, value + value = 0 := by decide

/-- A selected accepting affine transcript and a uniquely extensible
protected cofactor must together carry at least the full input width. -/
theorem protected_affine_certificate_query_floor {Address : Type}
    [Fintype Address] [DecidableEq Address]
    (fixedCells : Finset Address) (base : Address → ZMod 2)
    (accepted : (Address → ZMod 2) → Prop) (q : ℕ)
    (answers : (Address → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2))
    (leaf : ∀ word, answers word = answers base → accepted word)
    (unique : ∀ word, accepted word → (∀ i ∈ fixedCells, word i = base i) → word = base) :
    Fintype.card Address ≤ fixedCells.card + q := by
  classical
  let keep (word : Address → ZMod 2) : (↥fixedCells → ZMod 2) × (Fin q → ZMod 2) :=
    (fun i => word i, answers word)
  have injective : Function.Injective keep := by
    intro x y same
    have equalAnswers : answers x = answers y := congrArg Prod.snd same
    have equalProtected (i : Address) (inside : i ∈ fixedCells) : x i = y i :=
      congrFun (congrArg Prod.fst same) ⟨i, inside⟩
    let candidate := base + (x + y)
    have sameLeaf : answers candidate = answers base := by
      simp only [candidate, map_add, equalAnswers]
      funext i
      change answers base i + (answers y i + answers y i) = answers base i
      rw [binary_double_zero, add_zero]
    have sameCofactor (i : Address) (inside : i ∈ fixedCells) : candidate i = base i := by
      change base i + (x i + y i) = base i
      rw [equalProtected i inside, binary_double_zero, add_zero]
    have isBase := unique candidate (leaf candidate sameLeaf) sameCofactor
    funext i
    have sameAt : base i + (x i + y i) = base i := congrFun isBase i
    have cancel : x i + y i = 0 := add_left_cancel (sameAt.trans (add_zero (base i)).symm)
    simpa only [ZMod.neg_eq_self_mod_two] using eq_neg_iff_add_eq_zero.mpr cancel
  have count := Fintype.card_le_of_injective keep injective
  have powers : (2 : ℕ) ^ Fintype.card Address ≤ 2 ^ (fixedCells.card + q) := by
    simpa [Fintype.card_fun, pow_add] using count
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp powers

end SaturatedSummaryProof

theorem solution {Address : Type}
    [Fintype Address] [DecidableEq Address]
    (fixedCells : Finset Address) (base : Address → ZMod 2)
    (accepted : (Address → ZMod 2) → Prop) (q : ℕ)
    (answers : (Address → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2))
    (leaf : ∀ word, answers word = answers base → accepted word)
    (unique : ∀ word, accepted word → (∀ i ∈ fixedCells, word i = base i) → word = base) :
    Fintype.card Address ≤ fixedCells.card + q
    := by
  exact SaturatedSummaryProof.protected_affine_certificate_query_floor fixedCells base accepted q answers leaf unique
