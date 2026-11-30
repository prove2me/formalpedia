-- Prove2me | Theorems.hex_2f.hex_15.Thm_GlobalTheory_Mean4_WholeShift_chLieA_one
-- name    : GlobalTheory.Mean4.WholeShift.chLieA_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:50:59.634184+00:00
-- url     : https://prove2.me/theorems/2f15842f-9baa-54b9-9308-71148ab87db1
-- title:
--   Whole Shift: ch Lie A one
-- statement:
--   The Whole Shift construction uses the ch Lie A one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveClIsHomogeneous.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveClIsHomogeneous.lean#L71-L77

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_b0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClIsHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4 GlobalTheory.Mean4.WholeShift

theorem GlobalTheory.Mean4.WholeShift.chLieA_one (D : D7) (N j : ℕ) : chLieA D N j 1 = -lamA D.what₂.Tau N j := by sorry
