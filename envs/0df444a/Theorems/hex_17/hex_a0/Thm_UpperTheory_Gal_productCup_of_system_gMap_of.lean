-- Prove2me | Theorems.hex_17.hex_a0.Thm_UpperTheory_Gal_productCup_of_system_gMap_of
-- name    : UpperTheory.Gal.productCup_of_system.gMap_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:07:58.613955+00:00
-- url     : https://prove2.me/theorems/17a0995c-82dd-5b8f-ad1e-1d4a8d5e8dc2
-- title:
--   product Cup of system: g Map of
-- statement:
--   The product Cup of system construction uses the g Map of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PullbackKahlerOmegaBounded.lean#L154-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PullbackKahlerOmegaBounded.lean#L154-L211

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_87.hex_fe.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_OmMul
import Definitions.hex_ab.hex_82.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PullbackKahlerOmegaBounded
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

theorem UpperTheory.Gal.productCup_of_system.gMap_of :
    RYBasic → WdUni → GMap := by sorry
