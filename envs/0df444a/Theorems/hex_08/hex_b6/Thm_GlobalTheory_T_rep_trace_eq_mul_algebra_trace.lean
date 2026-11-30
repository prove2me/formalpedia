-- Prove2me | Theorems.hex_08.hex_b6.Thm_GlobalTheory_T_rep_trace_eq_mul_algebra_trace
-- name    : GlobalTheory.T.rep_trace_eq_mul_algebra_trace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:29:54.402422+00:00
-- url     : https://prove2.me/theorems/08b65064-3acf-4447-9458-853fcaee17b6
-- title:
--   T: rep trace eq mul algebra trace
-- statement:
--   The T construction uses the rep trace eq mul algebra trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepTraceEqMulAlgebraTraceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepTraceEqMulAlgebraTraceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_35.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepTraceEqMulAlgebraTrace
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_87.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepTraceEqMulAlgebraTraceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rep_trace_eq_mul_algebra_trace : ∀ (p : ℕ) [Fact p.Prime] (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ] (N h : ℕ), h = Module.finrank ℤ_[p] Λ * N → ∀ (ρ : Λ →ₐ[ℤ_[p]] Matrix (Fin h) (Fin h) ℤ_[p]) (a : Λ), (ρ a).trace = (N : ℤ_[p]) * Algebra.trace ℤ_[p] Λ a := by sorry
