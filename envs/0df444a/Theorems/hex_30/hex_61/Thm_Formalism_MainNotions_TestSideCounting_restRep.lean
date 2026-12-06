-- Prove2me | Theorems.hex_30.hex_61.Thm_Formalism_MainNotions_TestSideCounting_restRep
-- name    : Formalism.MainNotions.TestSideCounting.restRep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:27:43.735047+00:00
-- url     : https://prove2.me/theorems/3061eabf-d65d-53e1-9cfd-857d50305515
-- title:
--   Test Side Counting: rest Rep
-- statement:
--   The Test Side Counting construction uses the rest Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/ThetaInjHd.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/ThetaInjHd.lean#L46-L54

import Definitions.hex_6c.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePosOf
import Definitions.hex_09.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ThetaInjHd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.GradedWeylDivisibility
open Formalism.L2.G.Model (theta Hd nuL psi qf)
open Formalism.L2.G.Model.TS (fockR)

theorem Formalism.MainNotions.TestSideCounting.restRep : RestRep := by sorry
