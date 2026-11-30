-- Prove2me | Theorems.hex_46.hex_a0.Thm_GlobalTheory_Mean4_tendsto_log_div_nat
-- name    : GlobalTheory.Mean4.tendsto_log_div_nat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:45:41.522303+00:00
-- url     : https://prove2.me/theorems/46a0accc-2a45-5bc7-be35-f85890a31642
-- title:
--   Mean4: tendsto log div nat
-- statement:
--   The Mean4 construction uses the tendsto log div nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShapeFinalOfShapeChange.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShapeFinalOfShapeChange.lean#L28-L30

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_95.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ErrorFunctionalCoefficientBoundedStatement
import Definitions.hex_e1.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeFinalOfShapeChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.tendsto_log_div_nat (C : ℝ) : Tendsto (fun B : ℕ => C * Real.log B / B) atTop (𝓝 0) := by sorry
