-- Prove2me | Theorems.hex_42.hex_b3.Thm_GlobalTheory_JR_UnitChar_pow_one_sub_smul
-- name    : GlobalTheory.JR.UnitChar.pow_one_sub_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:10:25.056129+00:00
-- url     : https://prove2.me/theorems/42b3eef5-6640-503c-8f38-2e57c0d525a7
-- title:
--   Unit Char: pow one sub smul
-- statement:
--   The Unit Char construction uses the pow one sub smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L18-L33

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
variable {r : ℕ} {E : Type} [NontriviallyNormedField E] [StarRing E]

theorem GlobalTheory.JR.UnitChar.pow_one_sub_smul [IsUltrametricDist E] (P : Matrix (Fin r) (Fin r) E) (c s : E) (hP : P * P = s • P)
    (hζ : ‖1 - c * s‖ ≤ 1) (n : ℕ) : ∃ b : E, (1 - c • P) ^ n = 1 - b • P ∧ ‖b‖ ≤ ‖c‖ := by sorry
