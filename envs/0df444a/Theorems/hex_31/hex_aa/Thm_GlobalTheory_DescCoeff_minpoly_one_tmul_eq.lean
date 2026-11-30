-- Prove2me | Theorems.hex_31.hex_aa.Thm_GlobalTheory_DescCoeff_minpoly_one_tmul_eq
-- name    : GlobalTheory.DescCoeff.minpoly_one_tmul_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:52:38.241931+00:00
-- url     : https://prove2.me/theorems/31aafe12-ac2b-41c4-a3aa-af8d813db2ab
-- title:
--   Desc Coeff: minpoly one tmul eq
-- statement:
--   The Desc Coeff construction uses the minpoly one tmul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffMinpolyMemAdicCompletionIntegers.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffMinpolyMemAdicCompletionIntegers.lean#L28-L41

import Mathlib
import Definitions.hex_f0.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffMinpolyMemAdicCompletionIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
open Polynomial
open GlobalTheory GlobalTheory.DescCoeff

theorem GlobalTheory.DescCoeff.minpoly_one_tmul_eq {F B : Type} [Field F] [Ring B] [Algebra F B] [FiniteDimensional F B]
    (K : Type) [Field K] [Algebra F K] (y : B) :
    minpoly K ((1 : K) ⊗ₜ[F] y) = (minpoly F y).map (algebraMap F K) := by sorry
