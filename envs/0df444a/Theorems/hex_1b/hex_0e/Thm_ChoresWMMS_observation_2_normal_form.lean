-- Prove2me | Theorems.hex_1b.hex_0e.Thm_ChoresWMMS_observation_2_normal_form
-- name    : ChoresWMMS.observation_2_normal_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:15:44.074598+00:00
-- url     : https://prove2.me/theorems/1b0ee585-8db2-5442-9d88-fea5fe797973
-- title:
--   Observation 2 (Theorem 4): w.l.o.g. normal form of a fractional allocation
-- statement:
--   This is Observation 2 in the proof of Theorem 4 (Appendix C.1), together with the "without loss of generality" step that precedes it.
--
--   Consider the instance of Theorem 4 with groups $G_1,\dots,G_k$ and item blocks $M_1,\dots,M_k$, where $M_j=M^1_j\cup M^2_j$ for $j\ge2$, and $B_j=M_1\cup\dots\cup M_{j-1}\cup T_j$. Let $X=(f(a,e))$ be a fractional allocation: $0\le f(a,e)\le1$ and $\sum_a f(a,e)=1$ for every item $e$. Agent $a$'s cost is $\sum_e v_a(e)f(a,e)$.
--
--   For every fractional allocation $X$ there is a fractional allocation $X'=(f'(a,e))$ with the following three properties.
--
--   1. No agent's cost increases: for every agent $a$,
--   $$
--   \sum_e v_a(e)\,f'(a,e)\;\le\;\sum_e v_a(e)\,f(a,e).
--   $$
--   2. If $X$ satisfies Observation 1 (for each $i\in[k-1]$, no agent of a group $G_j$ with $j>i$ receives any part of an item of $B_{i+1}$), then so does $X'$.
--   3. $X'$ satisfies Observation 2: for every $i\in[k-1]$, if $f'(e,a)>0$ for some $e\in M^2_{i+1}$ and $a\in G_{i+1}$, then $f'(a',e')=0$ for every agent $a'\in G_i$ and every item $e'\notin M_1\cup\dots\cup M_{i+1}$.
--
--   In particular, every bound on agents' costs that $X$ satisfies is also satisfied by $X'$. So, in proving Theorem 4, one may assume that the allocation satisfies Observations 1 and 2, as Claim 13 does.
--
--   **Formalization Note.** Groups and blocks are 1-based as in the published definitions. "$e'\notin M_1\cup\dots\cup M_{i+1}$" is `i + 1 < T4.itemGroup e'`, and membership in $M^2_{i+1}$ and $B_{i+1}$ is `T4.isM2 (i+1)` and `T4.inB (i+1)`. The hypotheses of Observations 1 and 2 are stated exactly as in `ChoresWMMS.claim_13`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.1 (Proof of Theorem 4), p. 32, Properties 1-2 and Observation 2

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

theorem observation_2_normal_form (k : ℕ) [NeZero k] (X : FractionalAllocation (T4Agent k) (T4Item k)) :
    ∃ X' : FractionalAllocation (T4Agent k) (T4Item k),
      (∀ a, fracCost (thm4Instance k) X' a ≤ fracCost (thm4Instance k) X a) ∧
      ((∀ i, 1 ≤ i → i ≤ k - 1 → ∀ x : T4Item k, T4.inB (i + 1) x = true →
          ∀ a : T4Agent k, i < T4.agentGroup a → X.f a x = 0) →
        (∀ i, 1 ≤ i → i ≤ k - 1 → ∀ x : T4Item k, T4.inB (i + 1) x = true →
          ∀ a : T4Agent k, i < T4.agentGroup a → X'.f a x = 0)) ∧
      (∀ i, 1 ≤ i → i ≤ k - 1 →
        (∃ x : T4Item k, T4.isM2 (i + 1) x = true ∧
          ∃ a : T4Agent k, T4.agentGroup a = i + 1 ∧ 0 < X'.f a x) →
        ∀ a' : T4Agent k, T4.agentGroup a' = i → ∀ x' : T4Item k, i + 1 < T4.itemGroup x' →
          X'.f a' x' = 0) := by sorry

end ChoresWMMS
