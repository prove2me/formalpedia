-- Prove2me | Theorems.hex_2c.hex_7b.Thm_P2M_LateralTheory_CohomologicalPurity___freeP_apply_ae7352c29734
-- name    : P2M_LateralTheory_CohomologicalPurity___freeP_apply_ae7352c29734
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:29:12.658292+00:00
-- url     : https://prove2.me/theorems/2c7b8859-6545-5053-b2d6-167bdd9c9b11
-- title:
--   P2 M Lateral Theory Cohomological Purity   free P apply ae7352c29734: P2 M Lateral Theory Cohomological Purity   free P apply ae7352c29734
-- statement:
--   The P2 M Lateral Theory Cohomological Purity   free P apply ae7352c29734 construction uses the P2 M Lateral Theory Cohomological Purity   free P apply ae7352c29734 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokPfSurj.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokPfSurj.lean#L37-L42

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

theorem P2M_LateralTheory_CohomologicalPurity___freeP_apply_ae7352c29734 (R : Type) [CommRing R] {A B : PSh} (i : A ⟶ B) (V : Scheme.{0}ᵒᵖ)
    (m : ((freeP R).obj A).obj V) :
    (cokernel.π ((freeP R).map i)).app V (((freeP R).map i).app V m) = 0 := by sorry

alias «LateralTheory».«CohomologicalPurity».«π_freeP_apply» := P2M_LateralTheory_CohomologicalPurity___freeP_apply_ae7352c29734
