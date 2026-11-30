-- Prove2me | Theorems.hex_2a.hex_39.Thm_SmaleNinth_dual_marked_kernel_iff_infeasible
-- name    : SmaleNinth.dual_marked_kernel_iff_infeasible
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T15:22:17.378061+00:00
-- url     : https://prove2.me/theorems/2a3939a5-7a37-4fed-8f6e-5bdc34e6c2dc
-- title:
--   Real LP infeasibility is positivity in one coordinate of a homogeneous kernel
-- statement:
--   For any real LP, there is a nonnegative vector with a strictly positive marked coordinate in the kernel of the transpose of its slack-column matrix exactly when the LP is infeasible.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Optimization/LinearProgramming/Recovery/Slack.lean

import Definitions.hex_9c.hex_a4.Def_OAILP_Recovery_Slack
import Definitions.hex_c4.hex_b7.Def_OAILP_Specification
import Mathlib.Data.Real.Basic

open Matrix OAI.Optimization.LinearProgramming OAI.Optimization.LinearProgramming.Recovery
open scoped Matrix

theorem SmaleNinth.dual_marked_kernel_iff_infeasible {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    (∃ z : Fin (m+1) → ℝ, (slackColumns A b)ᵀ *ᵥ z = 0 ∧ 0 ≤ z ∧ 0 < z 0) ↔
      ¬ ∃ x : Fin d → ℝ, Feasible A b x := by sorry
