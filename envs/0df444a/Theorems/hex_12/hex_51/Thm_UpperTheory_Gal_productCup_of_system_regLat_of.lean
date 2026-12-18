-- Prove2me | Theorems.hex_12.hex_51.Thm_UpperTheory_Gal_productCup_of_system_regLat_of
-- name    : UpperTheory.Gal.productCup_of_system.regLat_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:57:38.977777+00:00
-- url     : https://prove2.me/theorems/12516840-35e1-5e8c-9bca-2403c962c9ea
-- title:
--   product Cup of system: reg Lat of
-- statement:
--   The product Cup of system construction uses the reg Lat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PRegLat.lean#L125-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PRegLat.lean#L125-L147

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_66.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PRegLat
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

theorem UpperTheory.Gal.productCup_of_system.regLat_of :
    Reg0 → Ker0 → RegLat := by sorry
