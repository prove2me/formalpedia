-- Prove2me | solution 1 for GlobalTheory.T.ncard_unitCells_dirichletLZeros_near_one_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:07:44.872638+00:00
-- url     : https://prove2.me/submissions/33cb3e3e-64fb-4a3c-9d87-78dd35718507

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
theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 3 ≤ Q → ∀ T : Finset (Σ N : ℕ, DirichletCharacter ℂ (N + 1) × ℂ), (∀ p ∈ T, ((p.1 + 1 : ℕ) : ℝ) ≤ Q ∧ p.2.1.IsPrimitive ∧ LFunction p.2.1 p.2.2 = 0 ∧ 1 - 1 / 400 ≤ p.2.2.re ∧ |p.2.2.im| ≤ Q) → ((((fun p : (Σ N : ℕ, DirichletCharacter ℂ (N + 1) × ℂ) => (⟨p.1, p.2.1, ⌊p.2.2.im⌋⟩ : Σ N : ℕ, DirichletCharacter ℂ (N + 1) × ℤ)) '' (T : Set (Σ N : ℕ, DirichletCharacter ℂ (N + 1) × ℂ))).ncard : ℕ) : ℝ) ≤ C * Q ^ ((1 : ℝ) / 8) := by
  first | exact @GlobalTheory.ZeroCells.ncard_cells_le | (intros; apply GlobalTheory.ZeroCells.ncard_cells_le <;> all_goals assumption)
