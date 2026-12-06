-- Prove2me | Theorems.hex_04.hex_73.Thm_Formalism_MainNotions_TestSideCounting_cloudBStep_of_rho
-- name    : Formalism.MainNotions.TestSideCounting.cloudBStep_of_rho
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T14:36:39.031172+00:00
-- url     : https://prove2.me/theorems/0473e0bd-2603-5c0a-aba6-bf86f3976623
-- title:
--   Test Side Counting: cloud BStep of rho
-- statement:
--   The Test Side Counting construction uses the cloud BStep of rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/CloudBStepOfRho.lean#L30-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/CloudBStepOfRho.lean#L30-L61

import Definitions.hex_a5.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_CloudBAtOfRho
import Definitions.hex_42.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_CloudBStepOfRho
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial

theorem Formalism.MainNotions.TestSideCounting.cloudBStep_of_rho (D : Formalism.BasicNotions.D7) (C CK CLa : ℝ) (hR : RhoStep C CK) : CloudBStep C CK CLa := by sorry
