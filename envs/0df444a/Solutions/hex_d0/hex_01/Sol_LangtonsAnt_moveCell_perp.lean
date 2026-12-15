-- Prove2me | solution 1 for LangtonsAnt.moveCell_perp
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:33.325981+00:00
-- url     : https://prove2.me/submissions/16c1666c-180c-4979-be5a-75be6b65c2bc

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch

open LangtonsAnt in
theorem solution {L₁ L₂ : Leveling} (h : Perp L₁ L₂) (a b : Int) (n₁ n₂ : Nat) (z : Cell) :
    moveCell L₁ a n₁ (moveCell L₂ b n₂ z) =
      if L₁.lev z < a then moveCell L₂ b n₂ z else moveCell L₂ b n₂ z + Cell.nsmul n₁ L₁.u := by
  have hl : L₁.lev (moveCell L₂ b n₂ z) = L₁.lev z := by
    unfold moveCell
    by_cases hb : L₂.lev z < b
    · rw [if_pos hb]
    · rw [if_neg hb, h.lev₁_nsmul]
  show (if L₁.lev (moveCell L₂ b n₂ z) < a then _ else _) = _
  rw [hl]
