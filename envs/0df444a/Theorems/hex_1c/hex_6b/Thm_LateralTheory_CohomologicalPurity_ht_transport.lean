-- Prove2me | Theorems.hex_1c.hex_6b.Thm_LateralTheory_CohomologicalPurity_ht_transport
-- name    : LateralTheory.CohomologicalPurity.ht_transport
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:07:01.588555+00:00
-- url     : https://prove2.me/theorems/1c6be7c4-8b8d-5309-a2b9-ca829fb02da0
-- title:
--   Cohomological Purity: ht transport
-- statement:
--   The Cohomological Purity construction uses the ht transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/ResLECompIsoOpenInfPreimageHomNaturality.lean#L8-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/ResLECompIsoOpenInfPreimageHomNaturality.lean#L8-L28

import Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
import Definitions.hex_46.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_ResLECompIsoOpenInfPreimageHomNaturality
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

theorem LateralTheory.CohomologicalPurity.ht_transport (q : ℕ) {J : Type} [SmallCategory J] (X Y : J → Spc) (X0 Y0 : Spc) (a : ∀ j, X0 ⟶ X j)
    (b : ∀ j, Y0 ⟶ Y j) (ma : ∀ {j k : J} (_ : j ⟶ k), X k ⟶ X j) (mb : ∀ {j k : J} (_ : j ⟶ k), Y k ⟶ Y j)
    (α : ∀ j, X j ≅ Y j) (α0 : X0 ≅ Y0) (hab : ∀ j, a j ≫ (α j).hom = α0.hom ≫ b j)
    (hm : ∀ j k (f : j ⟶ k), ma f ≫ (α j).hom = (α k).hom ≫ mb f) (n i : ℤ)
    (H : (∀ x : Ht q X0 n i, ∃ j, ∃ y, pull _ (a j) (tw q i) n y = x) ∧
      ∀ j y, pull _ (a j) (tw q i) n y = 0 → ∃ (k : J) (f : j ⟶ k), pull _ (ma f) (tw q i) n y = 0) :
    (∀ x : Ht q Y0 n i, ∃ j, ∃ y, pull _ (b j) (tw q i) n y = x) ∧
      ∀ j y, pull _ (b j) (tw q i) n y = 0 → ∃ (k : J) (f : j ⟶ k), pull _ (mb f) (tw q i) n y = 0 := by sorry
