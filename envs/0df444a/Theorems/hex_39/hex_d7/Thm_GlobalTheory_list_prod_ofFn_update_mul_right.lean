-- Prove2me | Theorems.hex_39.hex_d7.Thm_GlobalTheory_list_prod_ofFn_update_mul_right
-- name    : GlobalTheory.list_prod_ofFn_update_mul_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:33:08.800646+00:00
-- url     : https://prove2.me/theorems/39d74d72-4a13-5850-8f20-a3f8998af49c
-- title:
--   Global Theory: list prod of Fn update mul right
-- statement:
--   The Global Theory construction uses the list prod of Fn update mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ListProdUpdateConjugate.lean#L6-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ListProdUpdateConjugate.lean#L6-L40

import Mathlib
import Definitions.hex_1a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ListProdUpdateConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff
open GlobalTheory

theorem GlobalTheory.list_prod_ofFn_update_mul_right (M : Type) [Group M] (k : ℕ) (f : Fin k → M)
    (j : Fin k) (y : M) :
    (List.ofFn (Function.update f j (f j * y))).prod =
      (List.ofFn f).prod * ((List.ofFn fun i => if j < i then f i else 1).prod⁻¹ * y *
        (List.ofFn fun i => if j < i then f i else 1).prod) := by sorry
