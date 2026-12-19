-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.secrecyDefect_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:07.166024+00:00
-- url     : https://prove2.me/submissions/192c2412-06ef-49f7-bda8-48abf877d5b7

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Theorems.hex_02.hex_d0.Thm_CVQKD_Parallel_Extraction_pushforward_blockNorm_le

noncomputable section

section
/-! Finite classical blocks, with the unhalved sum of genuine block norms.
The generic normed-space algebra will be instantiated with HermitianTC. -/

open scoped BigOperators
namespace CVQKD.Parallel.Extraction

variable {Z K F V : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [DecidableEq K] in
/-- Both the real state and its ideal retained marginal change. -/
private theorem keyDefect_approximation [Nonempty K] (x y : K → V) :
    keyDefect x ≤ keyDefect y + blockNorm (fun k => x k - y k) := by
  have h := blockNorm_le_insert (centered x) (centered y)
  rw [← centered_sub] at h
  have h' := centered_blockNorm_le (fun k => x k - y k)
  unfold keyDefect
  linarith
end CVQKD.Parallel.Extraction
end

/-! Finite classical blocks, with the unhalved sum of genuine block norms.
The generic normed-space algebra will be instantiated with HermitianTC. -/
open scoped BigOperators
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
variable {Z K F V : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem solution [Nonempty K] (p : F → ℝ)
    (hp : ProbabilityWeights p) (h : F → Z → K) (x y : Z → V) :
    secrecyDefect p h x ≤ secrecyDefect p h y + blockNorm (fun z => x z - y z) := by
  have hf (f : F) : keyDefect (pushforward (h f) x) ≤
      keyDefect (pushforward (h f) y) + blockNorm (fun z => x z - y z) := by
    have h₁ := keyDefect_approximation (pushforward (h f) x) (pushforward (h f) y)
    rw [← pushforward_sub] at h₁
    exact h₁.trans (add_le_add le_rfl (pushforward_blockNorm_le (h f) _))
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun f _ => mul_le_mul_of_nonneg_left (hf f) (hp.1 f))
  simpa only [secrecyDefect, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, hp.2, one_mul] using hs
