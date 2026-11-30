-- Prove2me | Theorems.hex_32.hex_3b.Thm_APSCounting893_Main_sampled_resultant_nonzero
-- name    : APSCounting893.Main.sampled_resultant_nonzero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T08:26:45.791135+00:00
-- url     : https://prove2.me/theorems/323bc2f1-bc49-511f-99f4-93b0693e7076
-- title:
--   Remark 6.3 — The sampled resultant is nonzero for every sample
-- statement:
--   Let $I$ be a valid division-free rational circuit for a reduced map with $n>0$ inputs, $n+1$ outputs and image dimension $n$. For every integer tuple $\theta$ of the projection, affine-line and separating-form parameters, the actual normalized homogeneous resultant satisfies
--
--   $$R_\theta(\epsilon,w,t,T)\ne 0.$$
--
--   The tuple need not be a successful geometric choice or lie in the sampling grid. Consequently the trailing-coefficient operations used in the decision procedure have a nonzero input for every sample.
-- source:
--   Agarwal, Hari, Pandey and Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.3, printed p. 25, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
set_option autoImplicit false

theorem APSCounting893.Main.sampled_resultant_nonzero (I : APSCounting893.Main.ReducedCircuit) (theta : APSCounting893.Main.SampleTuple I) : APSCounting893.Main.rationalSampledResultant I theta ≠ 0 := by sorry
