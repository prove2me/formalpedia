-- Prove2me | Theorems.hex_00.hex_0f.Thm_ChoresWMMS_normalized_cost_function
-- name    : ChoresWMMS.normalized_cost_function
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:48:58.308263+00:00
-- url     : https://prove2.me/theorems/000f63d9-a81c-53ae-91d6-2456a2982585
-- title:
--   Normalized costs $c_{ih}=w_iv_{ih}/\mathrm{WMMS}_i$: row packings, $c_i(M)\le1$, $c_{ih}\le w^*$ (Lemma 3.3)
-- statement:
--   Normalizing each agent's costs by her weighted maximin share turns WMMS approximation into a bin-packing statement with bin capacities equal to the weights.
--
--   Let $I$ be a valid instance: agents $N$ with positive weights $w_j$ normalized so that $\sum_j w_j=1$, and chores $M$ with nonnegative additive costs $v_i$. Write $\mu_i=\mathrm{WMMS}_i$ and assume $\mu_i>0$ for every agent. Define the normalized cost function
--   $$
--   c_{ih}=\frac{w_i\,v_i(h)}{\mu_i}\qquad(i\in N,\ h\in M),
--   $$
--   and let $w^*=\max_j w_j$. Then:
--
--   1. (**Row-$i$ packing**) for every agent $i$ there is an integral assignment $(B^i_j)_{j\in N}$ of all chores with
--   $$
--   c_i(B^i_j)\le w_j\qquad\text{for all } j\in N;
--   $$
--   2. $c_i(M)\le 1$ for every agent $i$;
--   3. $c_{ih}\le w^*$ for every agent $i$ and chore $h$;
--   4. for every $C$, any allocation $A$ with $c_i(A_i)\le C\,w_i$ for all $i$ is a $C$-WMMS allocation of the original instance, i.e. $v_i(A_i)\le C\,\mu_i$.
--
--   The upper-bound analysis then works only with the matrix $(c_{ih})$ and the packing promise in item 1, never with the original costs.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', arXiv:2610.15520, Section 3, Lemma 3.3 (Normalized cost function), eq. (2), p. 4; mission resource companion to arXiv:2510.06581v2.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem normalized_cost_function {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) (hN : I.Normalized) (hμ : ∀ i, 0 < WMMS I i) :
    (∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ bundle B j, I.w i * I.v i h / WMMS I i ≤ I.w j) ∧
    (∀ i, ∑ h, I.w i * I.v i h / WMMS I i ≤ 1) ∧
    (∀ i h, I.w i * I.v i h / WMMS I i ≤ univ.sup' univ_nonempty I.w) ∧
    (∀ (C : ℝ) (A : M → N), (∀ i, ∑ h ∈ bundle A i, I.w i * I.v i h / WMMS I i ≤ C * I.w i) →
      IsApproxWMMS I C A) := by sorry

end ChoresWMMS
