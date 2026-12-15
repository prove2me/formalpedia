-- Prove2me | solution 1 for LangtonsAnt.Safe.mono
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:28.444674+00:00
-- url     : https://prove2.me/submissions/be655182-bf64-4db5-adb0-d9c469b869c1

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch

open LangtonsAnt in
theorem solution {L : Leveling} {s : Int} {k : Nat} {σ : State} (h : Safe L s k σ) {i : Nat} (hi : i ≤ k) :
    Safe L s i σ := by
  rcases h with ⟨h1, h2⟩ | h
  · left
    refine ⟨fun j hj => h1 j (by omega), ?_⟩
    by_cases e : i = k
    · rw [e]; exact h2
    · have := h1 i (by omega); omega
  · right
    exact fun j hj => h j (by omega)
