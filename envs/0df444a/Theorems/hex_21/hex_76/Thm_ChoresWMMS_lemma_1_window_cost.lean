-- Prove2me | Theorems.hex_21.hex_76.Thm_ChoresWMMS_lemma_1_window_cost
-- name    : ChoresWMMS.lemma_1_window_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:19:39.9979+00:00
-- url     : https://prove2.me/theorems/2176f2ae-38bf-55eb-9658-4230cbe0761e
-- title:
--   Claim 5 proof: the social cost of a window is at most $v_b$ of it for an agent $b$ active throughout
-- statement:
--   This is the "least-cost" bound on the social cost in the proof of Claim 5 (Section 4.2): an agent who stays active over a window of items pays for that window at least as much as the algorithm actually pays.
--
--   Let $(N,M,w,v)$ be an instance with items $e_1,\dots,e_m$, and consider a run of Algorithm 1 with some tie-breaking. In the round of $e_h$, the item goes to an active agent of smallest cost for it. Write $A^h_a$ for the items given to agent $a$ in rounds $1,\dots,h$, and $\mathrm{sc}^h(N)=\sum_{a} v_a(A^h_a)$. Let $S\subseteq\{e_1,\dots,e_h\}$ be a set of items and $b$ an agent who is active, $b\in N_{h'}$, in the round $h'$ of every item $e_{h'}\in S$. Then:
--
--   1. every item $e\in S$ is allocated, to an agent $a$ with $v_a(e)\le v_b(e)$;
--   2. the cost the algorithm pays for the items of $S$ is at most $b$'s cost of $S$:
--   $$\sum_{a\in N} v_a\bigl(A^h_a\cap S\bigr)\;\le\; v_b(S);$$
--   3. the social cost splits along $S$:
--   $$\mathrm{sc}^h(N)=\sum_{a\in N} v_a\bigl(A^h_a\cap S\bigr)+\sum_{a\in N} v_a\bigl(A^h_a\setminus S\bigr).$$
--
--   The paper applies this with $S=[d_{r_i}+1,d_{r_{i+1}}]$ and $b=a_{r_i}$ a delegating agent. Chaining items 2–3 over consecutive windows gives
--   $$\mathrm{sc}^{h-1}(N)\le v_{r_1}([1,d_{r_2}])+v_{r_2}([d_{r_2}+1,d_{r_3}])+\dots+v_{r_t}([d_{r_t}+1,h-1]).$$
--
--   **Formalization Note** A run is `IsAlgorithm1Run I own` (with `own e = none` exactly when no agent is active). Item $e$ is in round $h' = e.val + 1$, `activeSet I own e` is $N_{h'}$, and `bundleAfter own h a` is $A^h_a$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, p. 11, before Claim 6: 'Since the algorithm tries to allocate items to whoever values them the least, for each item e in [1, d_{r_2}], it is allocated to an agent whose cost of e is at most v_{r_1}(e). As a consequence, the social cost incurred by allocating [1, d_{r_2}] to agents is upper bounded by v_{r_1}([1, d_{r_2}]). Similarly ... sc^{h-1}(N) <= v_{r_1}([1, d_{r_2}]) + v_{r_2}([d_{r_2}+1, d_{r_3}]) + ... + v_{r_t}([d_{r_t}+1, h-1])'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem lemma_1_window_cost {n m : ℕ} (I : Instance (Fin n) (Fin m)) (own : Fin m → Option (Fin n))
    (hrun : IsAlgorithm1Run I own) (h : ℕ) (S : Finset (Fin m)) (hS : ∀ e ∈ S, e.val + 1 ≤ h)
    (b : Fin n) (hb : ∀ e ∈ S, b ∈ activeSet I own e) :
    (∀ e ∈ S, ∃ a, own e = some a ∧ I.v a e ≤ I.v b e) ∧
    ∑ a, I.cost a (bundleAfter own h a ∩ S) ≤ I.cost b S ∧
    socialCost I own h univ =
      ∑ a, I.cost a (bundleAfter own h a ∩ S) + ∑ a, I.cost a (bundleAfter own h a \ S) := by sorry

end ChoresWMMS
