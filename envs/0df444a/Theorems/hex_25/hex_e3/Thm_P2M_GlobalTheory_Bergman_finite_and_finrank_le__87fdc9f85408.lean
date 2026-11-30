-- Prove2me | Theorems.hex_25.hex_e3.Thm_P2M_GlobalTheory_Bergman_finite_and_finrank_le__87fdc9f85408
-- name    : P2M_GlobalTheory_Bergman_finite_and_finrank_le__87fdc9f85408
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:25:00.727341+00:00
-- url     : https://prove2.me/theorems/25e38db0-92cb-515d-97db-5c1b9f0e7ff6
-- title:
--   P2 M Global Theory Bergman finite and finrank le  87fdc9f85408: P2 M Global Theory Bergman finite and finrank le  87fdc9f85408
-- statement:
--   The P2 M Global Theory Bergman finite and finrank le  87fdc9f85408 construction uses the P2 M Global Theory Bergman finite and finrank le  87fdc9f85408 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/FiniteAndFinrankLeOfPointwise.lean#L116-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/FiniteAndFinrankLeOfPointwise.lean#L116-L132

import Mathlib
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FiniteAndFinrankLeOfPointwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Bergman
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem P2M_GlobalTheory_Bergman_finite_and_finrank_le__87fdc9f85408 [IsFiniteMeasure μ]
    [∀ x, FiniteDimensional ℂ (E x)] {r : ℕ} (hr : ∀ x, finrank ℂ (E x) ≤ r)
    (l : ∀ x, V →ₗ[ℂ] E x) (hint : ∀ f, Integrable (fun x => ‖l x f‖ ^ 2) μ)
    (hnorm : ∀ f, ‖f‖ ^ 2 = ∫ x, ‖l x f‖ ^ 2 ∂μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f x, ‖l x f‖ ^ 2 ≤ C * ‖f‖ ^ 2) :
    FiniteDimensional ℂ V ∧ (finrank ℂ V : ℝ) ≤ r * C * μ.real Set.univ := by sorry

alias «GlobalTheory».«Bergman».«finite_and_finrank_le'» := P2M_GlobalTheory_Bergman_finite_and_finrank_le__87fdc9f85408
