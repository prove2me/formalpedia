-- Prove2me | Theorems.hex_02.hex_e4.Thm_GlobalTheory_eq_zero_of_family_killing_graph
-- name    : GlobalTheory.eq_zero_of_family_killing_graph
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:20:27.539133+00:00
-- url     : https://prove2.me/theorems/02e48744-bc63-4937-8dea-65aab46d0ea0
-- title:
--   Global Theory: eq zero of family killing graph
-- statement:
--   The Global Theory construction uses the eq zero of family killing graph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MatrixFamilyCriticalRows.lean#L6-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MatrixFamilyCriticalRows.lean#L6-L116

import Mathlib
import Definitions.hex_68.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MatrixFamilyCriticalRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory

theorem GlobalTheory.eq_zero_of_family_killing_graph (p q : ℕ) (ι : Type) [Countable ι] (r : ℝ) (hr : 0 < r)
    (z₀ w : Matrix (Fin p) (Fin q) ℂ) (M : ι → ℂ → Matrix (Fin p) (Fin p ⊕ Fin q) ℂ)
    (hd : ∀ i a b, DifferentiableOn ℂ (fun t => M i t a b) (Metric.ball 0 r))
    (h0 : ∀ i a b, deriv (fun t => M i t a b) 0 = 0)
    (hk : ∀ t ∈ Metric.ball (0 : ℂ) r, ∃ i,
      M i t * Matrix.fromRows (z₀ + t • w) (1 : Matrix (Fin q) (Fin q) ℂ) = 0)
    (hR : ∀ i, ∃ R : Matrix (Fin p ⊕ Fin q) (Fin p) ℂ, M i 0 * R = 1) : w = 0 := by sorry
