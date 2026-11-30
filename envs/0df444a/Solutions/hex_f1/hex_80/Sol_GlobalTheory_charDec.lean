-- Prove2me | solution 1 for GlobalTheory.charDec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:15:57.988989+00:00
-- url     : https://prove2.me/submissions/ef5f9c53-073a-458d-b448-4eecd15db1e4

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_b4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIrrCharactersAndFinsumCentralIdempotentsEqStatement
import Definitions.hex_f5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansion
import Theorems.hex_f4.hex_59.Thm_GlobalTheory_CharDec_isClass_of_isChar
import Theorems.hex_c9.hex_81.Thm_GlobalTheory_CharDec_isChar_list_sum
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_CharDec_class_expand
import Theorems.hex_d2.hex_04.Thm_GlobalTheory_CharDec_char_decomp
import Theorems.hex_44.hex_b0.Thm_GlobalTheory_CharDec_char_norm_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory.CharDec
namespace GlobalTheory
theorem _root_.solution : ∀ (G : Type) [Group G] [Fintype G] (χ : G → ℂ), (IsChar χ → ∃ L : List (G → ℂ), (∀ ρ ∈ L, IsIrr ρ) ∧ χ = L.sum) ∧ (IsClass χ → χ = ∑ᶠ ρ ∈ {ρ : G → ℂ | IsIrr ρ}, ip χ ρ • ρ) ∧ (IsChar χ → IsClass χ) ∧ (IsChar χ → ip χ χ = 1 → IsIrr χ) ∧ (∀ L : List (G → ℂ), (∀ ρ ∈ L, IsChar ρ) → IsChar L.sum) := by
  intro G _ _ χ
  exact ⟨char_decomp χ, class_expand χ, fun h => isClass_of_isChar h, char_norm_one χ, isChar_list_sum⟩
end GlobalTheory
