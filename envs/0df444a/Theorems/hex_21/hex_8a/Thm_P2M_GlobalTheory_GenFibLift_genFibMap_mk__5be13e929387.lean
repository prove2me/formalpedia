-- Prove2me | Theorems.hex_21.hex_8a.Thm_P2M_GlobalTheory_GenFibLift_genFibMap_mk__5be13e929387
-- name    : P2M_GlobalTheory_GenFibLift_genFibMap_mk__5be13e929387
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:46:57.06477+00:00
-- url     : https://prove2.me/theorems/218aa0ef-5a52-55fa-a4fc-7c695a4a07a4
-- title:
--   P2 M Global Theory Gen Fib Lift gen Fib Map mk  5be13e929387: P2 M Global Theory Gen Fib Lift gen Fib Map mk  5be13e929387
-- statement:
--   The P2 M Global Theory Gen Fib Lift gen Fib Map mk  5be13e929387 construction uses the P2 M Global Theory Gen Fib Lift gen Fib Map mk  5be13e929387 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleLiftGenericFibreOfFactorization.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleLiftGenericFibreOfFactorization.lean#L40-L47

import Mathlib
import Definitions.hex_a4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFibMapAlgebraMap
import Definitions.hex_61.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleLiftGenericFibreOfFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
noncomputable section
open GlobalTheory GlobalTheory.GenFibLift
open GlobalTheory.LocAcyc

theorem P2M_GlobalTheory_GenFibLift_genFibMap_mk__5be13e929387 {T E O : Type} [CommRing T] [CommRing E] [CommRing O] [Algebra T E]
    [Algebra T O] (ψ : E →ₐ[T] O) (e : E) (t : nonZeroDivisors T) :
    genFibMap ψ (IsLocalization.mk' (GenFib T E) e (den t)) =
      IsLocalization.mk' (GenFib T O) (ψ e) (den t) := by sorry

alias «GlobalTheory».«GenFibLift».«genFibMap_mk'» := P2M_GlobalTheory_GenFibLift_genFibMap_mk__5be13e929387
