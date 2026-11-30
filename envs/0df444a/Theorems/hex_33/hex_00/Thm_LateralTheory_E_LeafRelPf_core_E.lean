-- Prove2me | Theorems.hex_33.hex_00.Thm_LateralTheory_E_LeafRelPf_core_E
-- name    : LateralTheory.E.LeafRelPf.core_E
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:29:41.13693+00:00
-- url     : https://prove2.me/theorems/33007b4c-2d0b-5db5-9b6e-34d82fa7bbb6
-- title:
--   Leaf Rel Pf: core E
-- statement:
--   The Leaf Rel Pf construction uses the core E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L65-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L65-L91

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafRelPf
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] {A B : CochainComplex C ℤ} (φ : A ⟶ B)
  [HomologicalComplex.HasHomotopyCofiber φ] (M : CochainComplex C ℤ)

theorem LateralTheory.E.LeafRelPf.core_E (p k : ℤ) (hk : k + 1 = p)
    (hI : ∀ b : Cochain B M (p + 1), δ (p + 1) (p + 1 + 1) b = 0 → ∀ g : Cochain A M p,
      δ p (p + 1) g = (Cochain.ofHom φ).comp b (zero_add _) → ∃ y : Cochain B M p, δ p (p + 1) y = b)
    (hS : ∀ a : Cochain A M p, δ p (p + 1) a = 0 → ∃ (c : Cochain B M p) (e : Cochain A M k),
      δ p (p + 1) c = 0 ∧ a = (Cochain.ofHom φ).comp c (zero_add p) + δ k p e)
    (z : Cochain (mappingCone φ) M (p + 1)) (hz : δ (p + 1) (p + 1 + 1) z = 0) :
    ∃ y : Cochain (mappingCone φ) M p, δ p (p + 1) y = z := by sorry
