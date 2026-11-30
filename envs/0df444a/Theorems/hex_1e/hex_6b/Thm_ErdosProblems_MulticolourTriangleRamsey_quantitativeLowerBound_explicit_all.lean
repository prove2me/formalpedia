-- Prove2me | Theorems.hex_1e.hex_6b.Thm_ErdosProblems_MulticolourTriangleRamsey_quantitativeLowerBound_explicit_all
-- name    : ErdosProblems.MulticolourTriangleRamsey.quantitativeLowerBound_explicit_all
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:18.478977+00:00
-- url     : https://prove2.me/theorems/1e6bcfff-e6dc-47ac-b313-77288050b26b
-- title:
--   ErdosProblems.MulticolourTriangleRamsey.quantitativeLowerBound_explicit_all
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MulticolorTriangleRamsey | external Lean 4.33.1 validation; bundle SHA256 5e423a288537515dc44d408ae78404638fc8edef2d065a20614dd79cba62ea87

import Mathlib
import Definitions.hex_c1.hex_17.Def_MulticolorTriangleRamsey
set_option autoImplicit true
open ErdosProblems ErdosProblems.MulticolourTriangleRamsey
open Filter Finset SimpleGraph
open scoped Topology

theorem ErdosProblems.MulticolourTriangleRamsey.quantitativeLowerBound_explicit_all :
    ∀ k : ℕ, 2 ≤ k →
      (((1 : ℝ) / (6 * Real.exp 38)) *
        (k : ℝ) ^ ((1 : ℝ) / 3) / Real.log (k : ℝ)) ^ k ≤
          (triangleRamseyNumber k : ℝ) := by sorry
