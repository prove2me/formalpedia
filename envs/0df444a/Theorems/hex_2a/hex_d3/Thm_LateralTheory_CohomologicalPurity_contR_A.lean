-- Prove2me | Theorems.hex_2a.hex_d3.Thm_LateralTheory_CohomologicalPurity_contR_A
-- name    : LateralTheory.CohomologicalPurity.contR_A
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:03:46.464941+00:00
-- url     : https://prove2.me/theorems/2ad3f48d-17d0-51e5-ae3f-4e136fa9e1fa
-- title:
--   Cohomological Purity: cont R A
-- statement:
--   The Cohomological Purity construction uses the cont R A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffChaseGeoOf.lean#L198-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffChaseGeoOf.lean#L198-L207

import Definitions.hex_fa.hex_7d.Def_Development_EtaleCohomology_CohomologicalPurity_EtalePurityContinuityOffClosedOfLocalAndChase
import Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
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

theorem LateralTheory.CohomologicalPurity.contR_A (q : ℕ) {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (I1 I2 : Ideal A) {J : Type}
    [SmallCategory J] (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
    (t : D ⟶ (Functor.const J).obj (CommRingCat.of B)) (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ)
    (m i : ℤ) (H : HtOffCont q φ I2 D s t m i) :
    ContR q (sysA I1 I2 D s) (limA φ I1 I2) (conA φ I1 I2 D s t he) m i := by sorry
