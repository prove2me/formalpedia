-- Prove2me | Theorems.hex_09.hex_a2.Thm_RSGPaper_QuarticNumericClauseStep_clause_step
-- name    : RSGPaper.QuarticNumericClauseStep.clause_step
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:53:10.276952+00:00
-- url     : https://prove2.me/theorems/09a2cc2f-cc2c-560b-99d7-9f9ad2b52c85
-- title:
--   Encoding the step of an individual clause
-- statement:
--   With field and position storage and a valid raw clause at positive side length, the executable clause step encodes the typed step built from the clause directions.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericClauseStep.clause_step :
∀ (fuel : RSGRecognition.Word) (s : ℕ),
  RSGPaper.QuarticNumericDirectionsCorrect.FieldRoom fuel s →
    RSGPaper.QuarticNumericStepPositions.PositionFits (RSGPaper.QuarticNumericDirections.config fuel s) →
      0 < s →
        ∀ (c : RSGPaper.QuarticNumericSAT.RawGuardClause),
          RSGPaper.QuarticNumericClauseInput.ValidClause s c →
            ∀
              (R :
                RSGPaper.QuarticGraphColors.Rules
                  (fun (x : RSGPaper.QuarticGraphSteps.Channel) => RSGPaper.QuarticCanonicalProfiles.posWidth s)
                  fun (x : RSGPaper.QuarticGraphSteps.Channel) => RSGPaper.QuarticCanonicalProfiles.labWidth s),
              RSGPaper.QuarticNumericKernelCorrect.StepMask
                (RSGPaper.QuarticNumericGlobalForms.base (RSGPaper.QuarticNumericDirections.config fuel s)) R
                (RSGPaper.QuarticGraphColors.Step.clause
                  (RSGPaper.QuarticGuardTable.clauseDirections (RSGPaper.QuarticNumericSATCorrect.decode s c)))
                (RSGPaper.QuarticNumericSteps.clauseStep (RSGPaper.QuarticNumericDirections.config fuel s) c) := by sorry
