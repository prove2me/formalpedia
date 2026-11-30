-- Prove2me | Theorems.hex_36.hex_ea.Thm_GlobalTheory_T_left_mul_matrix_ring_hom_trace
-- name    : GlobalTheory.T.left_mul_matrix_ring_hom_trace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:31:07.893251+00:00
-- url     : https://prove2.me/theorems/36ea78af-2dbe-53a5-9c83-4bc4213fcd0e
-- title:
--   T: left mul matrix ring hom trace
-- statement:
--   The T construction uses the left mul matrix ring hom trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftMulMatrixRingHomTraceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftMulMatrixRingHomTraceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulMatrixRingHomTrace
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_7b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulMatrixRingHomTraceStatement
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

theorem GlobalTheory.T.left_mul_matrix_ring_hom_trace : ∀ (O : Type) [CommRing O] (R Λ : Type) [CommRing R] [CommRing Λ] [Algebra R Λ] (n : ℕ) (b : Module.Basis (Fin n) R Λ) (φ : R →+* O), (∃ ρ : Λ →+* Matrix (Fin n) (Fin n) O, ⇑ρ = fun a : Λ => ((Algebra.leftMulMatrix b a).transpose).map φ) ∧ ∀ a : Λ, (((Algebra.leftMulMatrix b a).transpose).map φ).trace = φ (Algebra.trace R Λ a) := by sorry
