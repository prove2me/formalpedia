-- Prove2me | Theorems.hex_3a.hex_f6.Thm_PositivityTheory_ThKF0_RealL_hasDerivAt_ec
-- name    : PositivityTheory.ThKF0.RealL.hasDerivAt_ec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:01:46.310917+00:00
-- url     : https://prove2.me/theorems/3af6d2f9-06be-5dbe-a0fa-1b651ef834e6
-- title:
--   Real L: has Deriv At ec
-- statement:
--   The Real L construction uses the has Deriv At ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/HasDerivAtEc.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/HasDerivAtEc.lean#L21-L25

import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
import Definitions.hex_36.hex_8e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_HasDerivAtEc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory
open scoped Real ContDiff RealInnerProductSpace FourierTransform
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.RealL

theorem PositivityTheory.ThKF0.RealL.hasDerivAt_ec (c : ℂ) (t : ℝ) : HasDerivAt (fun s => c * ec s) (c * (2 * π * I) * ec t) t := by sorry
