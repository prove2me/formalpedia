-- Prove2me | Theorems.hex_09.hex_c8.Thm_P2M_LateralTheory_CohomologicalPurity_exact_app_of___79a29e4c61a7
-- name    : P2M_LateralTheory_CohomologicalPurity_exact_app_of___79a29e4c61a7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:55:04.643741+00:00
-- url     : https://prove2.me/theorems/09c82e4a-49cf-552b-8cdd-fbac13dc4b87
-- title:
--   P2 M Lateral Theory Cohomological Purity exact app of   79a29e4c61a7: P2 M Lateral Theory Cohomological Purity exact app of   79a29e4c61a7
-- statement:
--   The P2 M Lateral Theory Cohomological Purity exact app of   79a29e4c61a7 construction uses the P2 M Lateral Theory Cohomological Purity exact app of   79a29e4c61a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokInjPf.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokInjPf.lean#L6-L12

import Definitions.hex_c0.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPfSurj
import Definitions.hex_fc.hex_56.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity

theorem P2M_LateralTheory_CohomologicalPurity_exact_app_of___79a29e4c61a7 {R : Type} [CommRing R] {F G : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)} (f : F ⟶ G)
    (V : Scheme.{0}ᵒᵖ) (m : G.obj V) (hm : (cokernel.π f).app V m = 0) : ∃ n, f.app V n = m := by sorry

alias «LateralTheory».«CohomologicalPurity».«exact_app_of_π» := P2M_LateralTheory_CohomologicalPurity_exact_app_of___79a29e4c61a7
