-- Prove2me | Theorems.hex_35.hex_c2.Thm_UpperTheory_Gal_productCup_of_system_edgeInj_of
-- name    : UpperTheory.Gal.productCup_of_system.edgeInj_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:35:07.282671+00:00
-- url     : https://prove2.me/theorems/35c29e3b-822e-588e-a231-b1b4faf1800d
-- title:
--   product Cup of system: edge Inj of
-- statement:
--   The product Cup of system construction uses the edge Inj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PEdgeInj.lean#L35-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PEdgeInj.lean#L35-L161

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_1e.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PEdgeInj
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

theorem UpperTheory.Gal.productCup_of_system.edgeInj_of :
    WdUni → EdgeInj := by sorry
