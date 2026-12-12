-- Prove2me | solution 2 for FoldedCubeStarConesSNF.fc_m4_mod4_clock
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:23:11.546318+00:00
-- url     : https://prove2.me/submissions/a62bfc5e-a1b7-4155-a843-09e641a412b3

theorem solution (s : Nat) :
    (s = 0 → ((1 + s) * (1 + s) * 4 ≠ s * s) ∧ ((2 + s) * (2 + s) = 4 * (1 + s) * (1 + s))) ∧
    (s = 1 → (1 + 1) * (1 + 1) = 4 * (s * s)) := by
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · subst hs; simp
  · subst hs; decide
