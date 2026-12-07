-- Prove2me | solution 1 for CityAIROM.cr_unsalted_attack
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:21.820483+00:00
-- url     : https://prove2.me/submissions/b84ffc65-7dc0-41d0-a4be-474d3027db66

import Mathlib
import Definitions.hex_c9.hex_5e.Def_CityAIROM

namespace CityAIROM.PSol

theorem cr_unsalted_attack' {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {S : ℕ} (hXY : Fintype.card Y < Fintype.card X)
    (hS : Fintype.card X ^ 2 ≤ 2 ^ S) :
    ∃ (adv : (X → Y) → Fin (2 ^ S)) (A : Fin (2 ^ S) → OComp X Y (X × X)),
      (∀ s, (A s).QueryBounded 0) ∧
        ∀ H : X → Y, ((A (adv H)).eval H).1 ≠ ((A (adv H)).eval H).2 ∧
          H ((A (adv H)).eval H).1 = H ((A (adv H)).eval H).2 := by
  classical
  have hX : Nonempty X := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hXY)
  obtain ⟨x0⟩ := hX
  let e := Fintype.equivFin (X × X)
  have hcard : Fintype.card (X × X) ≤ 2 ^ S := by
    rw [Fintype.card_prod, ← pow_two]; exact hS
  have hcol : ∀ H : X → Y, ∃ p : X × X, p.1 ≠ p.2 ∧ H p.1 = H p.2 := by
    intro H
    obtain ⟨x, x', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt H hXY
    exact ⟨(x, x'), hne, heq⟩
  let p : (X → Y) → X × X := fun H => Classical.choose (hcol H)
  let dec : Fin (2 ^ S) → X × X := fun s =>
    if h : s.val < Fintype.card (X × X) then e.symm ⟨s.val, h⟩ else (x0, x0)
  refine ⟨fun H => ⟨(e (p H)).val, lt_of_lt_of_le (e (p H)).isLt hcard⟩,
    fun s => OComp.ret (dec s), fun s O => by simp [OComp.queries], fun H => ?_⟩
  have hdec : dec ⟨(e (p H)).val, lt_of_lt_of_le (e (p H)).isLt hcard⟩ = p H := by
    simp only [dec, dif_pos (e (p H)).isLt, Fin.eta, Equiv.symm_apply_apply]
  simp only [OComp.eval, hdec]
  exact Classical.choose_spec (hcol H)

end CityAIROM.PSol

open CityAIROM in
theorem solution {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {S : ℕ} (hXY : Fintype.card Y < Fintype.card X)
    (hS : Fintype.card X ^ 2 ≤ 2 ^ S) :
    ∃ (adv : (X → Y) → Fin (2 ^ S)) (A : Fin (2 ^ S) → OComp X Y (X × X)),
      (∀ s, (A s).QueryBounded 0) ∧
        ∀ H : X → Y, ((A (adv H)).eval H).1 ≠ ((A (adv H)).eval H).2 ∧
          H ((A (adv H)).eval H).1 = H ((A (adv H)).eval H).2 := by
  exact CityAIROM.PSol.cr_unsalted_attack' hXY hS
