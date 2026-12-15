-- Prove2me | solution 1 for LangtonsAnt.Clear.safe
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:30.971375+00:00
-- url     : https://prove2.me/submissions/7e0b7ea8-53bd-421b-b6a5-70dde528d31d

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch

open LangtonsAnt in
theorem solution {L : Leveling} {s : Int} {k : Nat} {σ : State} (h : Clear L s k σ) : Safe L s k σ := by
  rcases h with h | h
  · left
    exact ⟨fun i hi => h i (by omega), by have := h k (Nat.le_refl k); omega⟩
  · right
    exact h
