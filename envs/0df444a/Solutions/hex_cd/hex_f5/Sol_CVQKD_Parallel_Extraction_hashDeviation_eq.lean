-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.hashDeviation_eq
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:11.152813+00:00
-- url     : https://prove2.me/submissions/2b16a816-1e91-42b3-af2f-46e98f44f575

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision

noncomputable section

/-! Exact two-universal collision algebra in a real inner-product space.
Its positive Gram-pair premise will be proved for the whitened PSD matrices. -/
open scoped BigOperators RealInnerProductSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
variable {Z K F V : Type*} [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem solution (h : Z → K) (x : Z → V) (k : K) :
    hashDeviation h x k = pushforward h x k -
      (Fintype.card K : ℝ)⁻¹ • ∑ z, x z := by
  simp only [hashDeviation, hashCoefficient, sub_smul, Finset.sum_sub_distrib,
    ← Finset.smul_sum, pushforward]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  split_ifs <;> simp
