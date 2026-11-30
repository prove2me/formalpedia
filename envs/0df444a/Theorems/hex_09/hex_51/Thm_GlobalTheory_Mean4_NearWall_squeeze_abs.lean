-- Prove2me | Theorems.hex_09.hex_51.Thm_GlobalTheory_Mean4_NearWall_squeeze_abs
-- name    : GlobalTheory.Mean4.NearWall.squeeze_abs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:44:20.827157+00:00
-- url     : https://prove2.me/theorems/0951ff41-e21a-585f-867d-bc0f347e9101
-- title:
--   Near Wall: squeeze abs
-- statement:
--   The Near Wall construction uses the squeeze abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallSmallnessOfDegrees.lean#L100-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallSmallnessOfDegrees.lean#L100-L115

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_27.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqDiscriminantMultipleStatement
import Definitions.hex_3b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSmallnessOfDegrees
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4 GlobalTheory.Mean4.NearWall
variable {D : D7} (Y : ShimX D.what₂.Tau)

theorem GlobalTheory.Mean4.NearWall.squeeze_abs (d C L L' g G x : ℝ) (hd : 0 ≤ d) (hL : 0 ≤ L) (hL' : 0 ≤ L') (hLL : L' ≤ 3 * L)
    (hg : 0 ≤ g) (hG : g ≤ G) (h1 : d * (-(C * L')) * g ≤ x) (h2 : x ≤ d * (C * L) * g) :
    |x| ≤ d * (3 * |C| * L) * G := by sorry
