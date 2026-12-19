-- Prove2me | Theorems.hex_32.hex_05.Thm_OnlineSelfishLB_lemma_4
-- name    : OnlineSelfishLB.lemma_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:00:09.797492+00:00
-- url     : https://prove2.me/theorems/32050a8e-e829-50bf-8f33-4d2dbb69f96a
-- title:
--   Lemma 4: Algorithm 1 is machine-side and job-side monotone
-- statement:
--   For every number $m$ of related machines, Algorithm 1 with independent rounding is machine-side monotone (raising one machine's positive reported speed never decreases its expected load $\sum_j x_{ij}p_j$, for every positive job sequence and every positive report of the others) and job-side monotone ($\sum_i x_{ij}/b_i$, with the reported speeds $b_i$, is non-increasing in job $j$'s positive reported size, for every state).
--
--   Differences from the source:
--   - encoding: the allocation returned by Algorithm 1/3 (fractional) and its monotonicity → the randomized online algorithm alg1 / alg3 q (fractional allocation + independent rounding), whose expected loads are ∑_j x_ij p_j; reason: p. 16: under independent rounding the expected load equals the fractional load, so the two monotonicities coincide
--   - reading: job j's completion time F_j and unit processing time with speeds s_i → computed with the reported speeds b_i; reason: the job sees the reported speeds; they are the true speeds when machines are truthful, which is the two-sided setting
--   - encoding: m machines with private speeds s_i > 0, jobs with sizes p_j > 0 (model, p. 4) → machines Fin m with 0 < m, jobs Fin n (0-based); hypotheses ∀ i, 0 < s i and ∀ j, 0 < p j; reason: Lean convention for the model's domain; p_1 = 0 is outside the model (Algorithm 1's doubling loop would not terminate)
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Lemma 4, p. 8

import Mathlib
import Definitions.hex_dc.hex_8a.Def_OnlineSelfishLB_LevelAlg

namespace OnlineSelfishLB

/-- **Lemma 4 (Two-Sided Monotonicity)** (Wang, Xu and Zhang, *Online Selfish Load Balancing*,
arXiv:2412.20711v3, Lemma 4, p. 8). The allocation returned by Algorithm 1 is both machine-side and
job-side monotone.

**Formalization Note.** `alg1` is Algorithm 1 with independent rounding: job `j` goes to machine
`i` with probability `x_ij`, so expected loads are `∑_j x_ij p_j` and the monotonicity of the
fractional allocation is that of the randomized algorithm (p. 14, p. 16). Machine-side
monotonicity (Definition 1) is for every increase of a positive reported speed, not only for
doublings. Job-side monotonicity (Definition 2) uses the reported speeds `b_i` in `∑_i x_ij / b_i`,
while Algorithm 1 splits by the rounded speeds, both as printed. The claim is for every number `m`
of machines. -/
theorem lemma_4 {m : ℕ} :
    MachineMonotone (alg1 (m := m)) ∧ JobMonotone (alg1 (m := m)) := by sorry

end OnlineSelfishLB
