-- Prove2me | Theorems.hex_0b.hex_02.Thm_GlobalTheory_T_trace_eq_sum_eigen_multiplicities
-- name    : GlobalTheory.T.trace_eq_sum_eigen_multiplicities
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:31:14.58199+00:00
-- url     : https://prove2.me/theorems/0b025627-edec-4983-8d1d-1882b1c6ab6a
-- title:
--   T: trace eq sum eigen multiplicities
-- statement:
--   The T construction uses the trace eq sum eigen multiplicities property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceEqSumEigenMultiplicitiesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceEqSumEigenMultiplicitiesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_81.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceEqSumEigenMultiplicities
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_29.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceEqSumEigenMultiplicitiesStatement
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

theorem GlobalTheory.T.trace_eq_sum_eigen_multiplicities : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ] (h : ℕ) (ρ : Λ → Matrix (Fin h) (Fin h) O), iSupIndep (fun σ : Λ →+* O => eig C ρ σ) → (⨆ σ : Λ →+* O, eig C ρ σ) = ⊤ → {σ : Λ →+* O | eig C ρ σ ≠ ⊥}.Finite ∧ ∀ S : Finset (Λ →+* O), (∀ σ, eig C ρ σ ≠ ⊥ → σ ∈ S) → ∀ a : Λ, algebraMap O C (ρ a).trace = ∑ σ ∈ S, (Module.finrank C (eig C ρ σ) : C) * algebraMap O C (σ a) := by sorry
