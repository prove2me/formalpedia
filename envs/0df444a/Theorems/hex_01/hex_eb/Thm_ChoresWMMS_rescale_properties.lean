-- Prove2me | Theorems.hex_01.hex_eb.Thm_ChoresWMMS_rescale_properties
-- name    : ChoresWMMS.rescale_properties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:49:51.490717+00:00
-- url     : https://prove2.me/theorems/01ebf0bb-b78e-5a9f-82f5-567fd7976f3a
-- title:
--   Theorem 1, step $I_2\to I_3$: rescaling gives $\sum_l w'_l=1$, $v'_i(M)=1$ and $\mathrm{WMMS}_i=w'_i$
-- statement:
--   This is step $I_2\to I_3$ in the proof of Theorem 1 (Appendix A.1, p. 27). Normalization turns property (2) into properties (2)–(3).
--
--   Let $I_2=(N,M,w,v)$ be an instance with positive weights and non-negative costs, and fix an agent $a_i$ with $v_i(M)>0$. Let $I_3=(N,M,w',v')$ be the rescaled instance with
--
--   $$
--   w'_j=\frac{w_j}{\sum_{l}w_l},\qquad v'_k(e)=\frac{v_k(e)}{v_k(M)} .
--   $$
--
--   If $a_i$ satisfies property (2) in $I_2$, i.e.
--
--   $$
--   \mathrm{WMMS}_i(I_2)=w_i\,\frac{v_i(M)}{\sum_l w_l},
--   $$
--
--   then:
--
--   1. $I_3$ is a valid instance;
--   2. its weights are normalized: $\sum_l w'_l=1$;
--   3. agent $a_i$ has total cost $v'_i(M)=1$, which is property (3);
--   4. property (2) still holds in $I_3$:
--   $$\mathrm{WMMS}_i(I_3)=w'_i\,\frac{v'_i(M)}{\sum_l w'_l},$$
--   so in particular $\mathrm{WMMS}_i(I_3)=w'_i$.
--
--   This is the claim that, after the scaling step, the instance satisfies properties (1)–(3). In a canonical instance every agent's WMMS equals her weight.
--
--   **Formalization Note.** $I_3$ is `rescale I`. The hypothesis $v_i(M)>0$ excludes agents whose costs are all zero, for whom the rescaled cost would be $0$ rather than $1$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.1, p. 27, step I2 -> I3 ('scale the weight of each agent by sum_l w_l, and scale the value of each item for agent a_i by v_i(M)'), producing properties (2) and (3) of p. 26

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

namespace ChoresWMMS

open Finset

theorem rescale_properties {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (i : N) (hc : 0 < I.cost i univ)
    (h2 : WMMS I i = I.w i * I.cost i univ / ∑ l, I.w l) :
    (rescale I).Valid ∧ (rescale I).Normalized ∧ (rescale I).cost i univ = 1 ∧
    WMMS (rescale I) i = (rescale I).w i * (rescale I).cost i univ / ∑ l, (rescale I).w l ∧
    WMMS (rescale I) i = (rescale I).w i := by sorry

end ChoresWMMS
