-- Prove2me | Theorems.hex_30.hex_10.Thm_UpperTheory_Gal_productCup_of_system_yKE_of
-- name    : UpperTheory.Gal.productCup_of_system.yKE_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T02:08:30.677389+00:00
-- url     : https://prove2.me/theorems/301044d2-d1e7-5081-92d4-d998d833644c
-- title:
--   product Cup of system: y KE of
-- statement:
--   The product Cup of system construction uses the y KE of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/ExistsInv.lean#L41-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/ExistsInv.lean#L41-L117

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_00.hex_87.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ExistsInv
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

theorem UpperTheory.Gal.productCup_of_system.yKE_of :
    LG → OmLoc → RYFT → Htpy → K1 → LocReg → ValBasic → RYBasic → YKE := by sorry
