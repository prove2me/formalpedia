-- Prove2me | Theorems.hex_21.hex_e9.Thm_Prove2MeWrightLogConcavityCounterfamily_boundary_and_interior
-- name    : Prove2MeWrightLogConcavityCounterfamily.boundary_and_interior
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:37:48.996287+00:00
-- url     : https://prove2.me/theorems/21e934df-0ae2-51aa-b11b-db5e88c8b50b
-- title:
--   Strict midpoint failures for both full small-parameter families
-- statement:
--   For all sufficiently small t>0, the densities with parameters (1−t,0) and (1−3t,t) both have a strict midpoint log-concavity violation about x=1/2. The interior pair satisfies the positive gamma expression associated with the threshold criterion. [Original source](https://arxiv.org/pdf/2212.07974v2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/ferreira-simon-wright/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/FerreiraSimonWright.lean)
-- source:
--   Ferreira and Simon, On the log-concavity of the Wright function, §6.4, first implication, https://arxiv.org/pdf/2212.07974v2

import Definitions.hex_cb.hex_63.Def_Prove2MeWrightLogConcavityCounterfamily

open Prove2MeWrightLogConcavityCounterfamily

open scoped BigOperators

theorem Prove2MeWrightLogConcavityCounterfamily.boundary_and_interior :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/3 ∧ ∀ t : ℝ, 0 < t → t < e →
      MidpointFailure (1-t) 0 ∧ 0 < thresholdExpression (1-3*t) t ∧
      MidpointFailure (1-3*t) t := by sorry
