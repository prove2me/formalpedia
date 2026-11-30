-- Prove2me | Theorems.hex_44.hex_1d.Thm_LateralTheory_CohomologicalPurity_locT_isColimit
-- name    : LateralTheory.CohomologicalPurity.locT_isColimit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:42:58.658719+00:00
-- url     : https://prove2.me/theorems/441d4043-728e-5fa2-9dc4-b5c97e755874
-- title:
--   Cohomological Purity: loc T is Colimit
-- statement:
--   The Cohomological Purity construction uses the loc T is Colimit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L128-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L128-L150

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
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
variable {A B : Type} [CommRing A] [CommRing B] (f : A) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (φ : A →+* B) (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))
  (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ)

theorem LateralTheory.CohomologicalPurity.locT_isColimit [IsFiltered J] (hc : IsColimit (Cocone.mk _ t)) :
    Nonempty (IsColimit (Cocone.mk _ (locT f D s φ t he))) := by sorry
