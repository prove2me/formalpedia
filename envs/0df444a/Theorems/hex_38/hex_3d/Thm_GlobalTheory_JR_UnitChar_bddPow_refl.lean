-- Prove2me | Theorems.hex_38.hex_3d.Thm_GlobalTheory_JR_UnitChar_bddPow_refl
-- name    : GlobalTheory.JR.UnitChar.bddPow_refl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:48:02.229278+00:00
-- url     : https://prove2.me/theorems/383dc820-aa64-533c-aef4-61be40d188a6
-- title:
--   Unit Char: bdd Pow refl
-- statement:
--   The Unit Char construction uses the bdd Pow refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L56-L61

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

theorem GlobalTheory.JR.UnitChar.bddPow_refl [IsUltrametricDist E] (hstar : ∀ y : E, ‖star y‖ = ‖y‖) (w : Fin r → E) (a : E) (ha : a ≠ 0)
    (hN : star w ⬝ᵥ w = a + star a) : BddPow (refl w a ha hN) := by sorry
