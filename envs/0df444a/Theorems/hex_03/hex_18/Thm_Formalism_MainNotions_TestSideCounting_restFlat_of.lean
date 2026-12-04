-- Prove2me | Theorems.hex_03.hex_18.Thm_Formalism_MainNotions_TestSideCounting_restFlat_of
-- name    : Formalism.MainNotions.TestSideCounting.restFlat_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:05:37.85162+00:00
-- url     : https://prove2.me/theorems/031892f0-8497-52cd-bd6b-55e6cbf60a0b
-- title:
--   Test Side Counting: rest Flat of
-- statement:
--   The Test Side Counting construction uses the rest Flat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FockSumRight.lean#L47-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FockSumRight.lean#L47-L139

import Definitions.hex_84.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4Realisable
import Definitions.hex_7c.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockSumRight
import Theorems.hex_ca.hex_36.Thm_Formalism_L2_G_Model_kapR_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
open Formalism.L2.G.Model (kapR kapR_alg)
set_option maxHeartbeats 1600000

theorem Formalism.MainNotions.TestSideCounting.restFlat_of (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 : ℝ)
    (hXi : RestXi D CLa Ck Crk Cdeg CH CE C6 C18) (hRe : RestReal D CLa Ck Crk Cdeg) :
    RestFlat D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 := by sorry
