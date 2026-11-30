-- Prove2me | Theorems.hex_0c.hex_38.Thm_GlobalTheory_JR_UnitChar_hom_eq_one_of_bddPow
-- name    : GlobalTheory.JR.UnitChar.hom_eq_one_of_bddPow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:47:16.179665+00:00
-- url     : https://prove2.me/theorems/0c38b537-12ae-572b-87bc-fbd0ca2cb82f
-- title:
--   Unit Char: hom eq one of bdd Pow
-- statement:
--   The Unit Char construction uses the hom eq one of bdd Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L157-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitaryGroupPositiveCharacterTrivialAndUnimodula.lean#L157-L183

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

theorem GlobalTheory.JR.UnitChar.hom_eq_one_of_bddPow [IsUltrametricDist E] (hstar : ∀ y : E, ‖star y‖ = ‖y‖) (h2 : (2 : E) ≠ 0)
    {M : Type} [Monoid M] (φ : unitaryGroup (Fin r) E →* M) (hφ : ∀ g, BddPow g → φ g = 1)
    (g : unitaryGroup (Fin r) E) : φ g = 1 := by sorry
