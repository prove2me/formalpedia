-- Prove2me | Theorems.hex_16.hex_6d.Thm_GlobalTheory_T_standardAdelicCharFinite_superDiagonalSum_integral_eq_one
-- name    : GlobalTheory.T.standardAdelicCharFinite_superDiagonalSum_integral_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:42:50.413663+00:00
-- url     : https://prove2.me/theorems/166d3160-1755-54e1-b608-cedb7121426f
-- title:
--   T: standard Adelic Char Finite super Diagonal Sum integral eq one
-- statement:
--   The T construction uses the standard Adelic Char Finite super Diagonal Sum integral eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardAdelicCharFiniteSuperDiagonalSumIntegralStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardAdelicCharFiniteSuperDiagonalSumIntegralStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharFiniteSuperDiagonalSumIntegral
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_6b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharFiniteSuperDiagonalSumIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.standardAdelicCharFinite_superDiagonalSum_integral_eq_one : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ) (u : GL (Fin n) (Af E)), u ∈ GlobalTheory.SmGL.unipB (Af E) (Fin n) → u ∈ GroundTheory.Automorphic.AdelicGLn.integralFiniteGL E n → psiFin (GlobalTheory.Whittaker.superDiag u) = 1 := by sorry
