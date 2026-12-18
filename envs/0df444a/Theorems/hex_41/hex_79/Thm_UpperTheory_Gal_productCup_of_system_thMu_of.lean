-- Prove2me | Theorems.hex_41.hex_79.Thm_UpperTheory_Gal_productCup_of_system_thMu_of
-- name    : UpperTheory.Gal.productCup_of_system.thMu_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:32:22.0338+00:00
-- url     : https://prove2.me/theorems/41793370-5314-56cf-8a4d-29dc9e91ba9a
-- title:
--   product Cup of system: th Mu of
-- statement:
--   The product Cup of system construction uses the th Mu of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/RowMuNull.lean#L141-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/RowMuNull.lean#L141-L150

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_bc.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_RowMuNull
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

theorem UpperTheory.Gal.productCup_of_system.thMu_of :
    Det → ThMu := by sorry
