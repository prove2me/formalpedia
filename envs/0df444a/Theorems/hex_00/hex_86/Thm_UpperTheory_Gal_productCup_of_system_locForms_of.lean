-- Prove2me | Theorems.hex_00.hex_86.Thm_UpperTheory_Gal_productCup_of_system_locForms_of
-- name    : UpperTheory.Gal.productCup_of_system.locForms_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T02:06:40.830198+00:00
-- url     : https://prove2.me/theorems/0086dcaf-cad1-500a-bf94-956ef92ce8de
-- title:
--   product Cup of system: loc Forms of
-- statement:
--   The product Cup of system construction uses the loc Forms of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PLocForms.lean#L68-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PLocForms.lean#L68-L104

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_45.hex_28.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HsSum
import Definitions.hex_d8.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLocForms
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

theorem UpperTheory.Gal.productCup_of_system.locForms_of :
    LocOne → LocForms := by sorry
