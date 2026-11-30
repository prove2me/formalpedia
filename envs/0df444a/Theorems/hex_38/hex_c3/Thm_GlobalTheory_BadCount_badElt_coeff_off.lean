-- Prove2me | Theorems.hex_38.hex_c3.Thm_GlobalTheory_BadCount_badElt_coeff_off
-- name    : GlobalTheory.BadCount.badElt_coeff_off
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:28:26.084611+00:00
-- url     : https://prove2.me/theorems/38c31560-6309-57d5-bb43-6ed5550cae2d
-- title:
--   Bad Count: bad Elt coeff off
-- statement:
--   The Bad Count construction uses the bad Elt coeff off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneSubGoodIdempotentEqBadTupleSums.lean#L92-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneSubGoodIdempotentEqBadTupleSums.lean#L92-L96

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_f6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSubGoodIdempotentEqBadTupleSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module Polynomial
open GlobalTheory GlobalTheory.BadCount
open Classical
variable (D : D7)
attribute [local instance] neZeroG factG

theorem GlobalTheory.BadCount.badElt_coeff_off (k : Fin 2) (S : Finset (Tup D k)) (h : G0g D.nd)
    (hh : ∃ kv : (Σ k : Fin 2, D.nd.PlG k), kv.1 ≠ k ∧ h kv ≠ 1) : (badElt D k S).coeff h = 0 := by sorry
