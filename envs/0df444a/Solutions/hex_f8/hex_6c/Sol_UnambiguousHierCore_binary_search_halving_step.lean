-- Prove2me | solution 1 for UnambiguousHierCore.binary_search_halving_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:04:43.895274+00:00
-- url     : https://prove2.me/submissions/a62f61b2-4db5-43c4-97be-bf9ab58c827c

import Definitions.hex_4a.hex_c4.Def_UnambiguousHierCore_9YZVAR

open UnambiguousHierCore

theorem solution (k lo v : Nat)
    (hlo : lo ≤ v) (hhi : v < lo + 2 ^ (k + 1)) :
    let mid := lo + 2 ^ k
    (v < mid ∧ lo ≤ v ∧ v < lo + 2 ^ k) ∨
    (mid ≤ v ∧ mid ≤ v ∧ v < mid + 2 ^ k) := by
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
    rw [Nat.pow_succ]; omega
  dsimp only
  by_cases h : v < lo + 2 ^ k
  · exact Or.inl ⟨h, hlo, h⟩
  · exact Or.inr ⟨by omega, by omega, by omega⟩
