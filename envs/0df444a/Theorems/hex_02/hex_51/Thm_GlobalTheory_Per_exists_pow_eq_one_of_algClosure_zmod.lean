-- Prove2me | Theorems.hex_02.hex_51.Thm_GlobalTheory_Per_exists_pow_eq_one_of_algClosure_zmod
-- name    : GlobalTheory.Per.exists_pow_eq_one_of_algClosure_zmod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:53:17.430618+00:00
-- url     : https://prove2.me/theorems/025109ae-3f7d-5da3-8495-8a2dfc62d7a6
-- title:
--   Per: exists pow eq one of alg Closure zmod
-- statement:
--   The Per construction uses the exists pow eq one of alg Closure zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyClosureHomTiltField.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyClosureHomTiltField.lean#L10-L18

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_be.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTiltRootOfUnity
import Definitions.hex_0f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisAlt
import Definitions.hex_2b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyClosureHomTiltField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Per

theorem GlobalTheory.Per.exists_pow_eq_one_of_algClosure_zmod (l : ℕ) [hl : Fact l.Prime] (a : AlgebraicClosure (ZMod l))
    (ha : a ≠ 0) : ∃ m : ℕ, 0 < m ∧ ¬ l ∣ m ∧ a ^ m = 1 := by sorry
