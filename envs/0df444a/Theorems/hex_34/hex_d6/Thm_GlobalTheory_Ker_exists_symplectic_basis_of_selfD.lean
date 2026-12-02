-- Prove2me | Theorems.hex_34.hex_d6.Thm_GlobalTheory_Ker_exists_symplectic_basis_of_selfD
-- name    : GlobalTheory.Ker.exists_symplectic_basis_of_selfD
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:09:06.028697+00:00
-- url     : https://prove2.me/theorems/34d69dc3-6adf-5dce-9322-d8f39b02537d
-- title:
--   Ker: exists symplectic basis of self D
-- statement:
--   The Ker construction uses the exists symplectic basis of self D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsSymplecticBasisOfSelfD.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsSymplecticBasisOfSelfD.lean#L9-L15

import Mathlib
import Definitions.hex_ab.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_Fischer
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_6e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLetterRowWeightDictionary
import Definitions.hex_27.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplecticBasisOfSelfD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.SW hiding Level

theorem GlobalTheory.Ker.exists_symplectic_basis_of_selfD : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E]
    (r : ℕ) (X : Data E r), SelfD X X.Λ →
    ∃ (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (_ : Fin g ≃ X.Ψ × Fin r), IsSympl X bas := by sorry
