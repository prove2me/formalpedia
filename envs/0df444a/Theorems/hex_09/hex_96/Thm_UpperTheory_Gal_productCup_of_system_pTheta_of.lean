-- Prove2me | Theorems.hex_09.hex_96.Thm_UpperTheory_Gal_productCup_of_system_pTheta_of
-- name    : UpperTheory.Gal.productCup_of_system.pTheta_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:46:52.086885+00:00
-- url     : https://prove2.me/theorems/0996fc85-e9b8-52af-a598-e06a445f18d0
-- title:
--   product Cup of system: p Theta of
-- statement:
--   The product Cup of system construction uses the p Theta of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PPTheta.lean#L49-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PPTheta.lean#L49-L189

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_1e.hex_5e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PWdUni
import Definitions.hex_67.hex_85.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PPTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct

theorem UpperTheory.Gal.productCup_of_system.pTheta_of :
    MJ → ThMu → ThMuLat → KapInd → LatA → ActsLin → GoodZ → SysBasic → SysOk → PTheta := by sorry
