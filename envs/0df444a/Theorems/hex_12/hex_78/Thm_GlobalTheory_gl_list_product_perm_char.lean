-- Prove2me | Theorems.hex_12.hex_78.Thm_GlobalTheory_gl_list_product_perm_char
-- name    : GlobalTheory.gl_list_product_perm_char
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:50:29.876053+00:00
-- url     : https://prove2.me/theorems/1278a7f3-1a26-583e-b805-c2b629cf252f
-- title:
--   Global Theory: gl list product perm char
-- statement:
--   The Global Theory construction uses the gl list product perm char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraProductListIsCharacterAndPermInvari.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraProductListIsCharacterAndPermInvari.lean#L74-L77

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a8.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionExteriorProductAssocCommStatement
import Definitions.hex_98.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionCharacterRestrictionDecompStatement
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvari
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

theorem GlobalTheory.gl_list_product_perm_char : ∀ (g : ℕ) [Fact g.Prime] (L L' : List (Pc g)) (n : ℕ), n = degL L → (∀ p ∈ L, IsChar p.2) → IsChar (hcL L n) ∧ (L.Perm L' → hcL L n = hcL L' n) := by sorry
