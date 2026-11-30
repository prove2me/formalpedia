-- Prove2me | Theorems.hex_30.hex_75.Thm_P2M_GlobalTheory_GenFibLift_exists_of_mk__eq_zero_50e8136c5c72
-- name    : P2M_GlobalTheory_GenFibLift_exists_of_mk__eq_zero_50e8136c5c72
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:46:54.705703+00:00
-- url     : https://prove2.me/theorems/30755723-a4bd-5059-bee3-ca250d3721f8
-- title:
--   P2 M Global Theory Gen Fib Lift exists of mk  eq zero 50e8136c5c72: P2 M Global Theory Gen Fib Lift exists of mk  eq zero 50e8136c5c72
-- statement:
--   The P2 M Global Theory Gen Fib Lift exists of mk  eq zero 50e8136c5c72 construction uses the P2 M Global Theory Gen Fib Lift exists of mk  eq zero 50e8136c5c72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleLiftGenericFibreOfFactorization.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleLiftGenericFibreOfFactorization.lean#L32-L38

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

theorem P2M_GlobalTheory_GenFibLift_exists_of_mk__eq_zero_50e8136c5c72 {T O : Type} [CommRing T] [CommRing O] [Algebra T O] (a : O)
    (m : Algebra.algebraMapSubmonoid O (nonZeroDivisors T))
    (h : IsLocalization.mk' (GenFib T O) a m = 0) :
    ∃ t : nonZeroDivisors T, algebraMap T O t * a = 0 := by sorry

alias «GlobalTheory».«GenFibLift».«exists_of_mk'_eq_zero» := P2M_GlobalTheory_GenFibLift_exists_of_mk__eq_zero_50e8136c5c72
