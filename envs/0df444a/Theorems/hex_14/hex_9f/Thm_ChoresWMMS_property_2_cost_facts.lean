-- Prove2me | Theorems.hex_14.hex_9f.Thm_ChoresWMMS_property_2_cost_facts
-- name    : ChoresWMMS.property_2_cost_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:40:08.929689+00:00
-- url     : https://prove2.me/theorems/149f886b-8fd2-5785-976f-cfbe19e17fa7
-- title:
--   Property 2 cost facts: $v_i(e)=v_{i+1}(e)$ beyond $M_{i+1}$, and $v_{i+1}(e')=w_{i+1}>\tfrac12w_{i+1}=v_i(e')$ on $M^2_{i+1}$
-- statement:
--   These are the two cost facts that justify Property 2 in the proof of Theorem 4 (Appendix C.1, p. 32). The setting is the hard instance of Section 5.1: agents form groups $G_1,\dots,G_k$, every agent of $G_j$ has the same valuation $v_j$, and items form blocks $M_1,\dots,M_k$ with $M_i=M_i^1\cup M_i^2$ for $i\ge2$. Fix a group index $i$.
--
--   1. **Far items are valued equally by neighbouring groups.** For every item $e\notin M_1\cup\dots\cup M_{i+1}$, i.e. $e\in M_t$ with $t>i+1$,
--   $$
--   v_i(e)=v_{i+1}(e).
--   $$
--   2. **Items of $M^2_{i+1}$ are twice as expensive for $G_{i+1}$ as for $G_i$.** For every $e'\in M^2_{i+1}$,
--   $$
--   v_{i+1}(e')=w_{i+1}>\tfrac12 w_{i+1}=v_i(e').
--   $$
--
--   The paper states: "because $e\notin\bigcup_{t=1}^{i+1}M_t$, both agents have the same value for $e$. Second, observe that $v_{i+1}(e')=w_{i+1}>\frac12w_{i+1}=v_i(e')$." Together, these facts make the exchange in Property 2 cost-neutral for the agent of $G_{i+1}$ and strictly cheaper for the agent of $G_i$.
--
--   **Formalization Note** `T4.cost k j x` is the cost $v_j(x)$ of item $x$ for an agent of group $j$, and `T4.weight k j` is $w_j$; both come from the published instance definition with $\Delta=2^k$. `T4.itemGroup e` is the block index $t$ with $e\in M_t$, and `T4.isM2 (i+1) e'` says $e'\in M^2_{i+1}$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.1, Property 2, p. 32: 'because e ∉ ⋃_{t=1}^{i+1} M_t, both agents have the same value for e. Second, observe that v_{i+1}(e') = w_{i+1} > 1/2 w_{i+1} = v_i(e')'; instance of Section 5.1, p. 16.

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem property_2_cost_facts (k i : ℕ) :
    (∀ e : T4Item k, i + 1 < T4.itemGroup e →
      T4.cost k i e = T4.cost k (i + 1) e) ∧
    (∀ e' : T4Item k, T4.isM2 (i + 1) e' = true →
      T4.cost k (i + 1) e' = T4.weight k (i + 1) ∧
      T4.cost k i e' = T4.weight k (i + 1) / 2 ∧
      T4.cost k i e' < T4.cost k (i + 1) e') := by sorry

end ChoresWMMS
