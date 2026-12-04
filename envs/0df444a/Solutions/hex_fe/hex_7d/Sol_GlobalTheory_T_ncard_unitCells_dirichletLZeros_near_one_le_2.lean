-- Prove2me | solution 2 for GlobalTheory.T.ncard_unitCells_dirichletLZeros_near_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:45.424149+00:00
-- url     : https://prove2.me/submissions/361cab59-77d6-4950-b42a-8ce1a99bacbd

import Mathlib
import Definitions.hex_e5.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NcardUnitCellsDirichletLZerosNearOneLe
import Mathlib
import Definitions.hex_06.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NcardUnitCellsDirichletLZerosNearOneLeStatement
import Theorems.hex_36.hex_84.Thm_GlobalTheory_ZeroCells_ncard_cells_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 3 ≤ Q → ∀ T : Finset (Σ N : ℕ, DirichletCharacter ℂ (N + 1) × ℂ), (∀ p ∈ T, ((p.1 + 1 : ℕ) : ℝ) ≤ Q ∧ p.2.1.IsPrimitive ∧ LFunction p.2.1 p.2.2 = 0 ∧ 1 - 1 / 400 ≤ p.2.2.re ∧ |p.2.2.im| ≤ Q) → ((((fun p : (Σ N : ℕ, DirichletCharacter ℂ (N + 1) × ℂ) => (⟨p.1, p.2.1, ⌊p.2.2.im⌋⟩ : Σ N : ℕ, DirichletCharacter ℂ (N + 1) × ℤ)) '' (T : Set (Σ N : ℕ, DirichletCharacter ℂ (N + 1) × ℂ))).ncard : ℕ) : ℝ) ≤ C * Q ^ ((1 : ℝ) / 8) := by
  first | exact @GlobalTheory.ZeroCells.ncard_cells_le | exact GlobalTheory.ZeroCells.ncard_cells_le | (intros; apply GlobalTheory.ZeroCells.ncard_cells_le <;> assumption)
end _root_.GlobalTheory.T
