-- Prove2me | Theorems.hex_42.hex_d8.Thm_APSCounting893_Main_symbolic_sampled_resultant_degree
-- name    : APSCounting893.Main.symbolic_sampled_resultant_degree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T09:23:45.341976+00:00
-- url     : https://prove2.me/theorems/42d87584-4726-5353-a8cc-104f807bf397
-- title:
--   Equation (6.3) — Joint degree bound for the actual symbolic resultant
-- statement:
--   Let $I$ be a reduced rational circuit, put $N=2n+1$, and let $d$ be its prescribed formal-degree bound. The total degree of the actual symbolic normalized homogeneous resultant, in all projection, line and separating-form parameters and all four auxiliary variables, satisfies
--   $$
--   \deg R_\Theta\le D_*=(N+1)(2N+1)d^N.
--   $$
--   The homogenizing degrees are fixed by the circuit before sampling. This is a joint degree bound, not merely a bound after numerical parameter specialization, and is the degree used in the specialization-stability and Schwartz–Zippel estimates.
-- source:
--   Agarwal, Hari, Pandey and Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 6.2, Equation (6.3), printed p. 24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_af.hex_2d.Def_APSCounting893_Main_SymbolicSampledResultant
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.symbolic_sampled_resultant_degree (I : ReducedCircuit) :
    (symbolicSampledResultant I).totalDegree ≤ sourceDStar I.n I.rawMap.d := by sorry
