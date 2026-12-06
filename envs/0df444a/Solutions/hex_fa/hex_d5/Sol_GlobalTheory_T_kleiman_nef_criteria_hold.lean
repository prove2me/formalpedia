-- Prove2me | solution 1 for GlobalTheory.T.kleiman_nef_criteria_hold
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:35:48.367872+00:00
-- url     : https://prove2.me/submissions/d338a2d7-5ff8-4f3b-860d-97ca41d909d8

import Mathlib
import Definitions.hex_aa.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KleimanNefCriteriaHold
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_01.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KleimanNefCriteriaHoldStatement
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Giv_kleimanNef_field_and_fibre
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2
set_option maxHeartbeats 1000000
theorem solution : KleimanNefIntersectionNonneg ∧ KleimanNefFStatement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Giv.kleimanNef_field_and_fibre | exact GlobalTheory.CompanionTheory.Ar.Giv.kleimanNef_field_and_fibre | (intros; apply GlobalTheory.CompanionTheory.Ar.Giv.kleimanNef_field_and_fibre <;> assumption)
