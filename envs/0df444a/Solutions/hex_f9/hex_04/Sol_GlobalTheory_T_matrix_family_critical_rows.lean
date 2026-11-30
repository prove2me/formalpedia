-- Prove2me | solution 1 for GlobalTheory.T.matrix_family_critical_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:42:01.837455+00:00
-- url     : https://prove2.me/submissions/ca2cdd70-37f1-47c8-9388-e49d8f2b701f

import Mathlib
import Definitions.hex_68.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MatrixFamilyCriticalRows
import Mathlib
import Definitions.hex_43.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MatrixFamilyCriticalRowsStatement
import Theorems.hex_02.hex_e4.Thm_GlobalTheory_eq_zero_of_family_killing_graph


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q : ℕ) (ι : Type) [Countable ι] (r : ℝ) (_ : 0 < r) (z₀ w : Matrix (Fin p) (Fin q) ℂ) (M : ι → ℂ → Matrix (Fin p) (Fin p ⊕ Fin q) ℂ), (∀ i a b, DifferentiableOn ℂ (fun t => M i t a b) (Metric.ball 0 r)) → (∀ i a b, deriv (fun t => M i t a b) 0 = 0) → (∀ t ∈ Metric.ball (0 : ℂ) r, ∃ i, M i t * Matrix.fromRows (z₀ + t • w) (1 : Matrix (Fin q) (Fin q) ℂ) = 0) → (∀ i, ∃ R : Matrix (Fin p ⊕ Fin q) (Fin p) ℂ, M i 0 * R = 1) → w = 0 := by
  first | exact @GlobalTheory.eq_zero_of_family_killing_graph | exact GlobalTheory.eq_zero_of_family_killing_graph | (intros; apply GlobalTheory.eq_zero_of_family_killing_graph <;> assumption)
end _root_.GlobalTheory.T
