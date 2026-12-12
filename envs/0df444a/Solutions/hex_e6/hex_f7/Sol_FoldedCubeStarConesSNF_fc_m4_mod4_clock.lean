-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_m4_mod4_clock
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:20:28.391773+00:00
-- url     : https://prove2.me/submissions/215205e3-f239-486f-a724-54a829968386

theorem solution (s : Nat) :
    (s = 0 → ((1 + s) * (1 + s) * 4 ≠ s * s) ∧ ((2 + s) * (2 + s) = 4 * (1 + s) * (1 + s))) ∧
    (s = 1 → (1 + 1) * (1 + 1) = 4 * (s * s)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h <;> simp
