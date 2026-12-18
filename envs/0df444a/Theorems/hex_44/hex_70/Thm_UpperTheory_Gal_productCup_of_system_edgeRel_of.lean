-- Prove2me | Theorems.hex_44.hex_70.Thm_UpperTheory_Gal_productCup_of_system_edgeRel_of
-- name    : UpperTheory.Gal.productCup_of_system.edgeRel_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:41:43.549857+00:00
-- url     : https://prove2.me/theorems/44708966-ed1e-5cd3-aa6c-fbdce95fea30
-- title:
--   product Cup of system: edge Rel of
-- statement:
--   The product Cup of system construction uses the edge Rel of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PEdgeRel.lean#L172-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PEdgeRel.lean#L172-L279

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_8e.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PEdgeRel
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

theorem UpperTheory.Gal.productCup_of_system.edgeRel_of :
    WdUni → EdgeRel := by sorry
