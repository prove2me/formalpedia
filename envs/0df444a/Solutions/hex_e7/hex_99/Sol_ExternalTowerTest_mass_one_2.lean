-- Prove2me | solution 2 for ExternalTowerTest.mass_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:03.152515+00:00
-- url     : https://prove2.me/submissions/d0250e9f-bcf3-4ced-856e-0a7c1d8289cc

import Mathlib
open Filter Topology
theorem solution (k : ℕ) : ((1 + (2 : ℝ)^k)/2) + ((1 - (2 : ℝ)^k)/2) = 1 := by
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp)
  | (dsimp; try rfl; try simp)
  | ring
  | omega
  | grind
  | aesop
