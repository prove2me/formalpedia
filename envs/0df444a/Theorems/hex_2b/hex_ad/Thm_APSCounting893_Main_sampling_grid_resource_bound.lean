-- Prove2me | Theorems.hex_2b.hex_ad.Thm_APSCounting893_Main_sampling_grid_resource_bound
-- name    : APSCounting893.Main.sampling_grid_resource_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T08:38:29.584278+00:00
-- url     : https://prove2.me/theorems/2bad826a-bc29-58f6-af5b-46897e871eec
-- title:
--   The sampling grid uses polynomially many random bits
-- statement:
--   Let $I$ be a reduced rational circuit, and let $L$ be the length of its circuit encoding. For the source degree bound
--   $$D_*=(N+1)(2N+1)d^N,$$
--   the specified sampling grid has size $M=2^k$ with
--   $$48D_*<M,\qquad k\le40(L+1)^2.$$
--   Thus one coordinate drawn uniformly from $\{1,\ldots,M\}$ requires only polynomially many unbiased random bits. The strict inequality comes from the convention of using the next power of two even when $48D_*$ is itself a power of two.
-- source:
--   Agarwal, Hari, Pandey and Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 6.2, Equation (6.3) and the power-of-two grid immediately before Equation (6.4), printed pp. 24–25, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.sampling_grid_resource_bound (I : ReducedCircuit) :
    ∃ k : ℕ, samplingGridSize I = 2^k ∧
      48 * sourceDStar I.n I.rawMap.d < samplingGridSize I ∧
      k ≤ polyBound 40 2 I.C.encode.length := by sorry
