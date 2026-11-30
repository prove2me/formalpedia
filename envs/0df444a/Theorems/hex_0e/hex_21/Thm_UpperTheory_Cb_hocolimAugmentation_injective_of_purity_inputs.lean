-- Prove2me | Theorems.hex_0e.hex_21.Thm_UpperTheory_Cb_hocolimAugmentation_injective_of_purity_inputs
-- name    : UpperTheory.Cb.hocolimAugmentation_injective_of_purity_inputs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:58:48.565242+00:00
-- url     : https://prove2.me/theorems/0e21be22-1276-5e31-90e7-0d2e711d938b
-- title:
--   Cb: hocolim Augmentation injective of purity inputs
-- statement:
--   The Cb construction uses the hocolim Augmentation injective of purity inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L352-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L352-L354

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut

theorem UpperTheory.Cb.hocolimAugmentation_injective_of_purity_inputs :
    LateralTheory.CohomologicalPurity.LeafAW → LateralTheory.CohomologicalPurity.LeafBd → LateralTheory.CohomologicalPurity.LeafExc → LateralTheory.CohomologicalPurity.LeafHens → LateralTheory.CohomologicalPurity.LeafIndExc → LateralTheory.CohomologicalPurity.LeafThom → LateralTheory.CohomologicalPurity.LeafChart → LateralTheory.CohomologicalPurity.LeafCl → LateralTheory.CohomologicalPurity.TubeCut.EtaleAugInjAt := by sorry
