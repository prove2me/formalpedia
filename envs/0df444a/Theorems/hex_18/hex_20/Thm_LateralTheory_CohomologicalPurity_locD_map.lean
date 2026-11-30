-- Prove2me | Theorems.hex_18.hex_20.Thm_LateralTheory_CohomologicalPurity_locD_map
-- name    : LateralTheory.CohomologicalPurity.locD_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:43:17.445011+00:00
-- url     : https://prove2.me/theorems/1820c623-35c4-551b-8cec-506301f50442
-- title:
--   Cohomological Purity: loc D map
-- statement:
--   The Cohomological Purity construction uses the loc D map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L108-L109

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
omit [CommRing B]

theorem LateralTheory.CohomologicalPurity.locD_map {j k : J} (g : j ⟶ k) (c : Localization.Away ((s.app j).hom f)) :
    (locD f D s).map g c = awMap (D.map g).hom _ _ (ocb_s_nat f D s g) c := by sorry
