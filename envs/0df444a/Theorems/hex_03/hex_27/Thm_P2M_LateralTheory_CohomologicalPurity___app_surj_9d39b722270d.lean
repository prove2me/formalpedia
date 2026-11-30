-- Prove2me | Theorems.hex_03.hex_27.Thm_P2M_LateralTheory_CohomologicalPurity___app_surj_9d39b722270d
-- name    : P2M_LateralTheory_CohomologicalPurity___app_surj_9d39b722270d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:29:13.377084+00:00
-- url     : https://prove2.me/theorems/0327ded8-701c-5beb-b73c-ff79a087124b
-- title:
--   P2 M Lateral Theory Cohomological Purity   app surj 9d39b722270d: P2 M Lateral Theory Cohomological Purity   app surj 9d39b722270d
-- statement:
--   The P2 M Lateral Theory Cohomological Purity   app surj 9d39b722270d construction uses the P2 M Lateral Theory Cohomological Purity   app surj 9d39b722270d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokPfSurj.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokPfSurj.lean#L52-L55

import Definitions.hex_04.hex_56.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPf
import Definitions.hex_c0.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPfSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
variable {R : Type} [CommRing R]

theorem P2M_LateralTheory_CohomologicalPurity___app_surj_9d39b722270d (R : Type) [CommRing R] {A B : PSh} (i : A ⟶ B) (V : Scheme.{0}ᵒᵖ) :
    Function.Surjective ((cokernel.π ((freeP R).map i)).app V) := by sorry

alias «LateralTheory».«CohomologicalPurity».«π_app_surj» := P2M_LateralTheory_CohomologicalPurity___app_surj_9d39b722270d
