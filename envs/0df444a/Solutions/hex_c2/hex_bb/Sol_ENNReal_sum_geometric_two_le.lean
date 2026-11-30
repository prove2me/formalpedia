-- Prove2me | solution 1 for ENNReal.sum_geometric_two_le
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:23:55.929055+00:00
-- url     : https://prove2.me/submissions/dfcb97c2-bec4-4da9-a8b5-41e17f050934

import Definitions.hex_84.hex_9e.Def_SourceProof_b5d33eb32eb2d0841ccf2c3d

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal


public section

open ENNReal

open ENNReal

theorem solution (n : ℕ) : ∑ i ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ i ≤ 2 := by
  first
  | exact Prove2MeSourceProof.h_b5d33eb32eb2d0841ccf2c3d
  | apply Prove2MeSourceProof.h_b5d33eb32eb2d0841ccf2c3d <;> assumption

