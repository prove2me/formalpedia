-- Prove2me | solution 1 for GlobalTheory.T.quotientMeasure_integration_formulas_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T14:17:40.572268+00:00
-- url     : https://prove2.me/submissions/1b01dfda-6761-4dd7-9b1f-db338ca0334c

import Mathlib
import Definitions.hex_33.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientMeasureIntegrationFormulasUnimodular
import Definitions.hex_1f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InvariantRadonFibre
import Definitions.hex_78.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientMeasureIntegrationFormulasUnimodularStatement
import Theorems.hex_9e.hex_17.Thm_GlobalTheory_Proof_quotientMeasure_integration_formulas_unimodular_quotientMeasures


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.QuotientMeasures := by
  first | exact @GlobalTheory.Proof.quotientMeasure_integration_formulas_unimodular.quotientMeasures | exact GlobalTheory.Proof.quotientMeasure_integration_formulas_unimodular.quotientMeasures | (intros; apply GlobalTheory.Proof.quotientMeasure_integration_formulas_unimodular.quotientMeasures <;> assumption)
end _root_.GlobalTheory.T
