-- Prove2me | Theorems.hex_42.hex_81.Thm_ChoresWMMS_round_weights_property_1
-- name    : ChoresWMMS.round_weights_property_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:55:48.228833+00:00
-- url     : https://prove2.me/theorems/4281ca75-fc46-5524-9d14-25ab5ddc0809
-- title:
--   Theorem 1, step $I\to I_1$: $w'_i=w_1/2^{p}$ with $w_i\le w'_i<2w_i$
-- statement:
--   This is step $I\to I_1$ in the proof of Theorem 1 (Appendix A.1, p. 26): weights are rounded up to powers-of-$\tfrac12$ fractions of the largest weight.
--
--   Let $I=(N,M,w,v)$ be an instance with positive weights and non-negative costs, and let $w_1=\max_j w_j$. For each agent $a_i$ set
--
--   $$
--   p_i=\Big\lfloor\log_{1/2}\frac{w_i}{w_1}\Big\rfloor,\qquad w'_i=\frac{w_1}{2^{p_i}},
--   $$
--
--   and let $I_1=(N,M,w',v)$; costs are unchanged. Then:
--
--   1. $I_1$ is again a valid instance, with the same costs as $I$;
--   2. an agent of largest weight keeps her weight: $w'_i=w_1$ whenever $w_i=w_1$;
--   3. for every agent $a_i$, property (1) holds: $w'_i=w_1/2^{p}$ for some non-negative integer $p$;
--   4. for every agent $a_i$,
--   $$
--   w_i\le w'_i<2w_i .
--   $$
--
--   Item 4 is the inequality "$w_i\le w'_i<2w_i$" that the paper uses in Claim 9 to show that the WMMS grows by at most a factor of two.
--
--   **Formalization Note.** $I_1$ is `roundWeights I`. The paper's $w_1$ is the largest weight `wmax I`, and the floor is `Int.floor` of `Real.logb (1/2)`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.1, p. 26, step I -> I1: p = floor(log_{1/2}(w_i/w_1)), w'_i = w_1/2^p, 'Accordingly, w_i <= w'_i < 2 w_i', and property (1)

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

namespace ChoresWMMS

open Finset

theorem round_weights_property_1 {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) :
    (roundWeights I).Valid ∧ (roundWeights I).v = I.v ∧
    (∀ i, I.w i = wmax I → (roundWeights I).w i = wmax I) ∧
    ∀ i, (∃ p : ℕ, (roundWeights I).w i = wmax I / 2 ^ p) ∧
      I.w i ≤ (roundWeights I).w i ∧ (roundWeights I).w i < 2 * I.w i := by sorry

end ChoresWMMS
