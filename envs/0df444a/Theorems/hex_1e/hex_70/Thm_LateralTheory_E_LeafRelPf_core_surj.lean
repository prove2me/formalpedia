-- Prove2me | Theorems.hex_1e.hex_70.Thm_LateralTheory_E_LeafRelPf_core_surj
-- name    : LateralTheory.E.LeafRelPf.core_surj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:29:55.413364+00:00
-- url     : https://prove2.me/theorems/1e704b6f-4519-4fb8-b15e-63ace443fc33
-- title:
--   Leaf Rel Pf: core surj
-- statement:
--   The Leaf Rel Pf construction uses the core surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L51-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelPf.lean#L51-L63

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

theorem LateralTheory.E.LeafRelPf.core_surj (d p : ℤ) (hp : p + 1 = d)
    (hE : ∀ z : Cochain (mappingCone φ) M (d + 1), δ (d + 1) (d + 1 + 1) z = 0 →
      ∃ y : Cochain (mappingCone φ) M d, δ d (d + 1) y = z)
    (a : Cochain A M d) (ha : δ d (d + 1) a = 0) : ∃ (c : Cochain B M d) (e : Cochain A M p),
      δ d (d + 1) c = 0 ∧ a = (Cochain.ofHom φ).comp c (zero_add d) + δ p d e := by sorry
