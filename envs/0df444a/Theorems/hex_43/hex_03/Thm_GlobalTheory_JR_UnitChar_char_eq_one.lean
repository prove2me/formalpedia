-- Prove2me | Theorems.hex_43.hex_03.Thm_GlobalTheory_JR_UnitChar_char_eq_one
-- name    : GlobalTheory.JR.UnitChar.char_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:10:20.463074+00:00
-- url     : https://prove2.me/theorems/4303e504-549b-5204-a7ed-f5da2c12b24e
-- title:
--   Unit Char: char eq one
-- statement:
--   The Unit Char construction uses the char eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L236-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L236-L251

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitChar
variable {E : Type} [NontriviallyNormedField E] [StarRing E]
variable {F : Type} [NontriviallyNormedField F] [NormedAlgebra F E]

theorem GlobalTheory.JR.UnitChar.char_eq_one [hU : Unram F E] (r : ℕ) (ch : unitaryGroup (Fin r) E →* ℝ) (hc : Continuous ch)
    (hpos : ∀ g, 0 < ch g) (g : unitaryGroup (Fin r) E) : ch g = 1 := by sorry
