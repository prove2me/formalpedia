-- Prove2me | Theorems.hex_0a.hex_cd.Thm_GlobalTheory_T_polyGrowth_strip_of_integral_monodromy
-- name    : GlobalTheory.T.polyGrowth_strip_of_integral_monodromy
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:32:48.41193+00:00
-- url     : https://prove2.me/theorems/0acd746b-3820-4990-a3f1-f925f4f737e4
-- title:
--   T: poly Growth strip of integral monodromy
-- statement:
--   The T construction uses the poly Growth strip of integral monodromy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolyGrowthSpreadOfIntegralMonodromyStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolyGrowthSpreadOfIntegralMonodromyStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyGrowthSpreadOfIntegralMonodromy
import Mathlib
import Definitions.hex_fb.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyGrowthSpreadOfIntegralMonodromyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polyGrowth_strip_of_integral_monodromy : ∀ (g m : ℕ) (lam : ℂ → Fin m → Fin g → ℂ) (C : ℝ) (k : ℕ) (P Q : Fin m → Fin m → ℤ), (∀ s : ℂ, s.re < 0 → ∀ j, lam (s + 2 * Real.pi * Complex.I) j = ∑ i, P j i • lam s i) → (∀ s : ℂ, s.re < 0 → ∀ j, lam s j = ∑ i, Q j i • lam (s + 2 * Real.pi * Complex.I) i) → (∀ s : ℂ, s.re < 0 → ‖Complex.exp s‖ ≤ 1 / 2 → |s.im| ≤ Real.pi → ‖lam s‖ ≤ C * (1 + ‖s‖) ^ k) → ∀ R : ℝ, ∃ C' : ℝ, ∀ s : ℂ, s.re < 0 → ‖Complex.exp s‖ ≤ 1 / 2 → |s.im| ≤ R → ‖lam s‖ ≤ C' * (1 + ‖s‖) ^ k := by sorry
