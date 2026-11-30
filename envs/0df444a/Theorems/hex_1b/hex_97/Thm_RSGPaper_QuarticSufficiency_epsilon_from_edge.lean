-- Prove2me | Theorems.hex_1b.hex_97.Thm_RSGPaper_QuarticSufficiency_epsilon_from_edge
-- name    : RSGPaper.QuarticSufficiency.epsilon_from_edge
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:06:02.958525+00:00
-- url     : https://prove2.me/theorems/1b979e88-a27f-58ab-a950-4156c556e6c7
-- title:
--   Forcing the profile parameter on a valid edge
-- statement:
--   A satisfying assignment, a profile in the stated representation, and the position of a valid edge determine the parameter used to build its exchanging witness.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticSufficiency.epsilon_from_edge :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side))
  (w : RSGPaper.QuarticGraphSteps.Channel → RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.QuarticGraphSteps.Bit),
  RSGPaper.QuarticSufficiency.Satisfies clauses w →
    ∀ (ε : RSGPaper.QuarticGraphSteps.Bit) (f : RSGPaper.QuarticSufficiency.ProfilesAt side),
      RSGPaper.QuarticSufficiency.Representation w ε f →
        ∀ (p : RSGPaper.QuarticSufficiency.PositionsAt side)
          (s :
            RSGPaper.QuarticGraphColors.Step fun (x : RSGPaper.QuarticGraphSteps.Channel) =>
              RSGPaper.QuarticCanonicalProfiles.posWidth side),
          RSGPaper.QuarticGraphColors.Valid (RSGPaper.QuarticGuardTable.rules clauses) s →
            p = RSGPaper.QuarticGraphColors.position (RSGPaper.QuarticGuardTable.rules clauses) s →
              (∀ (i : RSGPaper.QuarticGraphSteps.Factor), (RSGPaper.delta (p i)) (f i) 0 = 0) → ε = 0 := by sorry
