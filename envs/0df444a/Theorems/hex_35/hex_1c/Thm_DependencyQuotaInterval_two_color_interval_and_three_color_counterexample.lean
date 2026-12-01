-- Prove2me | Theorems.hex_35.hex_1c.Thm_DependencyQuotaInterval_two_color_interval_and_three_color_counterexample
-- name    : DependencyQuotaInterval.two_color_interval_and_three_color_counterexample
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:09:38.099997+00:00
-- url     : https://prove2.me/theorems/351cd292-41b2-5a66-b797-8ce7b2a08faf
-- title:
--   Two-color quota slices have no gaps, while three colors can create one
-- statement:
--   For every finite acyclic prerequisite digraph, every red/blue coloring, and every fixed red quota, the attainable blue counts among prerequisite-closed vertex sets have no gaps: if b₁≤b₂ are attainable, then every integer b between them is attainable. The three-color conclusion is witnessed by two disjoint prerequisite chains R₁→G₁→G₂→B₁ and R₂→B₂: with exactly one red and one blue selected, the attainable green counts are exactly 0 and 2, so 1 is missing.
-- source:
--   S03 candidate event S03:305; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Definitions.hex_9a.hex_8c.Def_T69S03QuotaInterval

theorem DependencyQuotaInterval.two_color_interval_and_three_color_counterexample : (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : DependencyQuotaInterval.FiniteDependencyDAG V) (isRed : V → Bool) (redQuota : ℕ), DependencyQuotaInterval.HasNoGaps G isRed redQuota) ∧ (∀ greenCount : ℕ, DependencyQuotaInterval.threeColorExampleFeasible greenCount ↔ greenCount = 0 ∨ greenCount = 2) := by sorry
