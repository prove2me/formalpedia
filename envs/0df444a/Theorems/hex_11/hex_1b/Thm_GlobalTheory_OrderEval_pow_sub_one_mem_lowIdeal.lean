-- Prove2me | Theorems.hex_11.hex_1b.Thm_GlobalTheory_OrderEval_pow_sub_one_mem_lowIdeal
-- name    : GlobalTheory.OrderEval.pow_sub_one_mem_lowIdeal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:44:09.754169+00:00
-- url     : https://prove2.me/theorems/111bb89b-2ae1-5db7-a856-bdf9f4f1ba45
-- title:
--   Order Eval: pow sub one mem low Ideal
-- statement:
--   The Order Eval construction uses the pow sub one mem low Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLevelOrderExponentsSmallValuationDetermina.lean#L151-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLevelOrderExponentsSmallValuationDetermina.lean#L151-L164

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_a1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSubDvdChoosePrimePowOfLtStatement
import Definitions.hex_74.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffAevalOneAddXPowSubOneNeZeroStatement
import Definitions.hex_dc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotDvdCoeffAevalOneAddXPowSubOneStatement
import Definitions.hex_d0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationPolynomialAtRootOfUnitySubOneStatement
import Definitions.hex_94.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLowCoeffNotDvdOfCongrMulStatement
import Definitions.hex_25.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExponentStrictlyLeastWeightStatement
import Definitions.hex_f3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLimitFamilyOfFiniteCoefficientsStatement
import Definitions.hex_81.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLevelOrderExponentsSmallValuationDetermina
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.OrderEval

theorem GlobalTheory.OrderEval.pow_sub_one_mem_lowIdeal {O : Type} [CommRing O] (ϖ : O) (l : ℕ) (hl : l.Prime)
    (hd : ϖ ∣ (l : O)) (n T a : ℕ) (ha : n + T ≤ a) :
    (1 + Polynomial.X : Polynomial O) ^ (l ^ a) - 1 ∈ lowIdeal (ϖ ^ n) T := by sorry
