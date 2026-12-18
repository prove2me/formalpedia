-- Prove2me | Theorems.hex_2d.hex_dc.Thm_UpperTheory_Gal_productCup_of_system_thT_of
-- name    : UpperTheory.Gal.productCup_of_system.thT_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:32:29.089711+00:00
-- url     : https://prove2.me/theorems/2ddc842f-d12c-547e-8fb1-634b32e945b6
-- title:
--   product Cup of system: th T of
-- statement:
--   The product Cup of system construction uses the th T of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/MemUniInr.lean#L198-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/MemUniInr.lean#L198-L201

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_84.hex_7f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_MemUniInr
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

theorem UpperTheory.Gal.productCup_of_system.thT_of :
    Det → ThT := by sorry
