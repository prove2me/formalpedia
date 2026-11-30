-- Prove2me | solution 1 for GlobalTheory.T.rep_trace_eq_mul_algebra_trace_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:03:16.744862+00:00
-- url     : https://prove2.me/submissions/e93ee66c-479d-4b16-9b60-04f116e358f9

import Mathlib
import Definitions.hex_fc.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepTraceEqMulAlgebraTraceDvr
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_7b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepTraceEqMulAlgebraTraceDvrStatement
import Theorems.hex_3d.hex_fa.Thm_GlobalTheory_finrank_eig_of_trace_eq_mul_trace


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ] (N h : ℕ) (ρ : Λ →+* Matrix (Fin h) (Fin h) O), (∀ a, (ρ a).trace = (N : O) * padicToO p O (Algebra.trace ℤ_[p] Λ a)) → ∀ τ : Λ →+* O, Module.finrank C (eig C (⇑ρ) τ) = N := by
  first | exact @GlobalTheory.finrank_eig_of_trace_eq_mul_trace | exact GlobalTheory.finrank_eig_of_trace_eq_mul_trace | (intros; apply GlobalTheory.finrank_eig_of_trace_eq_mul_trace <;> assumption)
end _root_.GlobalTheory.T
