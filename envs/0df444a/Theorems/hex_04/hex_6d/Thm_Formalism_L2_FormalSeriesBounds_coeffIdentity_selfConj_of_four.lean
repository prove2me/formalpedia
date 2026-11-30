-- Prove2me | Theorems.hex_04.hex_6d.Thm_Formalism_L2_FormalSeriesBounds_coeffIdentity_selfConj_of_four
-- name    : Formalism.L2.FormalSeriesBounds.coeffIdentity_selfConj_of_four
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:24:01.651794+00:00
-- url     : https://prove2.me/theorems/046d344f-5d05-54ff-b4ce-8b87044e24da
-- title:
--   Formal Series Bounds: coeff Identity self Conj of four
-- statement:
--   The Formal Series Bounds construction uses the coeff Identity self Conj of four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffIdentityPlainChartOfThree.lean#L128-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffIdentityPlainChartOfThree.lean#L128-L133

import Definitions.hex_5e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MixedCoefficientClosed
import Definitions.hex_31.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentityPlainChartOfThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds

theorem Formalism.L2.FormalSeriesBounds.coeffIdentity_selfConj_of_four (hA : GoodCurveClosed) (hB : OtherGroupCurvesClosed) (hC : MixedCoefficientClosed) (hD : BiadditiveOnColumns) : CoefficientIdentitySelfConjugate := by sorry
