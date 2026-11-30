-- Prove2me | Theorems.hex_1f.hex_38.Thm_RSGPaper_QuarticNumericClauseRowsCorrect_quadratic_list
-- name    : RSGPaper.QuarticNumericClauseRowsCorrect.quadratic_list
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:25:54.680156+00:00
-- url     : https://prove2.me/theorems/1f38ab0d-3f9f-56a3-b2d7-cb8dccc0fe76
-- title:
--   Ordered quadratic clause rows
-- statement:
--   For legal raw clauses, positive side length, and sufficient storage, the numeric quadratic rows encode the typed quadratic clause list in order in the given channel.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericClauseRowsCorrect.quadratic_list :
∀ (fuel : RSGRecognition.Word) (s : ℕ),
  RSGPaper.QuarticNumericDirectionsCorrect.FieldRoom fuel s →
    RSGPaper.QuarticNumericLocalForms.LabFits (RSGPaper.QuarticNumericDirections.config fuel s) →
      2 ^ RSGPaper.QuarticCanonicalProfiles.posWidth s ≤ List.length fuel →
        0 < s →
          ∀ (data : List RSGPaper.QuarticNumericSAT.RawGuardClause),
            (∀ c ∈ data, RSGPaper.QuarticNumericClauseInput.ValidClause s c) →
              ∀ (ops : RSGPaper.QuarticEffectiveGuards.Operations s) (j : RSGPaper.QuarticGraphSteps.Channel),
                List.Forall₂ RSGPaper.QuarticNumericLocalForms.EncodesEntry
                  (List.flatMap
                    (RSGPaper.QuarticNumericGuards.quadraticRows (RSGPaper.QuarticNumericDirections.config fuel s) ↑j)
                    data)
                  (RSGPaper.QuarticGuardClauseEntries.quadratic
                    (List.map (RSGPaper.QuarticNumericSATCorrect.decode s) data) j Bool.false ops.direction
                    ops.direction_correct ops.secondCouple ops.secondCouple_correct) := by sorry
