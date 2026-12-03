-- Prove2me | Theorems.hex_05.hex_6e.Thm_LateralTheory_E_ChasePf_cover2
-- name    : LateralTheory.E.ChasePf.cover2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:05:44.186553+00:00
-- url     : https://prove2.me/theorems/056ed3dc-8def-5db3-b4a7-355772b3eee8
-- title:
--   Chase Pf: cover2
-- statement:
--   The Chase Pf construction uses the cover2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChasePf.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChasePf.lean#L42-L47

import Definitions.hex_9f.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_DiagramChase
import Definitions.hex_c1.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ChasePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.StepSPf
open LateralTheory LateralTheory.E LateralTheory.E.ChasePf

theorem LateralTheory.E.ChasePf.cover2 {Y Y' Z : Scheme.{0}} (φ : Y ⟶ Y') (ψ : Y' ⟶ Z) (A B : Z.Opens) (hAB : A ⊔ B = ⊤) :
    Set.range (φ ⁻¹ᵁ (ψ ⁻¹ᵁ A)).ι ∪ Set.range (φ ⁻¹ᵁ (ψ ⁻¹ᵁ B)).ι = Set.univ := by sorry
