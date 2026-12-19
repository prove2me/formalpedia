-- Prove2me | Theorems.hex_29.hex_f2.Thm_ChoresWMMS_claim_13_share_split
-- name    : ChoresWMMS.claim_13_share_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:46:23.981506+00:00
-- url     : https://prove2.me/theorems/29f2b18c-d16a-58c5-b580-ed18887f3e33
-- title:
--   Claim 13: $G_p$ holds exactly the $1-\beta_{p-1}$ share of $M^2_p$
-- statement:
--   This is the accounting step "$1-\beta_{p-1}$ of the items in $M^2_p$" in the induction step of Claim 13 (Appendix C.1, p. 33).
--
--   Consider the Theorem 4 instance with $\Delta=2^k$. Let $X$ be a fractional allocation, where $f(a,e)\in[0,1]$ and $\sum_a f(a,e)=1$ for every item $e$. Recall that
--   $$
--   \beta_{p-1}=\frac{1}{|M^2_p|}\sum_{a\in G_{p-1},\ e\in M^2_p}f(a,e),\qquad |M^2_p|=n_p=\Delta^{p-1}.
--   $$
--   Let $2\le p\le k$. Assume that the items of $M^2_p$ are shared only among the agents of $G_{p-1}\cup G_p$, i.e. $f(a,e)=0$ whenever $e\in M^2_p$ and $a\notin G_{p-1}\cup G_p$. Then the total fraction of $M^2_p$ held by $G_p$ is
--
--   $$
--   \sum_{a\in G_p}\sum_{e\in M^2_p}f(a,e)=(1-\beta_{p-1})\,\Delta^{p-1}=(1-\beta_{p-1})\,|M^2_p| .
--   $$
--
--   In the paper, the hypothesis comes from Observation 1 and Observation 2 under the induction hypothesis $\beta_i<1$ for $i<p$. The identity is what turns "the $1-\beta_{p-1}$ part of $M^2_p$" into the term $(1-\beta_{p-1})\,v_p(M^2_p)$ of the group-$G_p$ cost estimate. All items of $M^2_p$ cost the same for $G_p$.
--
--   **Formalization Note** `betaShare k X i` is the platform definition of $\beta_i$, and `T4.isM2 p e` means $e\in M^2_p$. The count $|M^2_p|=\Delta^{p-1}$ comes from the proved theorem `ChoresWMMS.thm4_instance_counts`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.1, proof of Claim 13 (induction step), p. 33: 'the items allocated to G_p can be divided into four parts: 1 - β_{p-1} of the items in M_p^2, items in T_{p+1}, items in M_{p+1}^2, and other items'; β_i defined on p. 33.

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem claim_13_share_split (k : ℕ) (X : FractionalAllocation (T4Agent k) (T4Item k)) (p : ℕ)
    (hp : 2 ≤ p) (hpk : p ≤ k)
    (hz : ∀ a e, T4.isM2 p e = true → T4.agentGroup a ≠ p - 1 → T4.agentGroup a ≠ p →
      X.f a e = 0) :
    ∑ a ∈ univ.filter (fun a : T4Agent k => T4.agentGroup a = p),
        ∑ e ∈ univ.filter (fun e : T4Item k => T4.isM2 p e = true), X.f a e =
      (1 - betaShare k X (p - 1)) * ((2 : ℝ) ^ k) ^ (p - 1) := by sorry

end ChoresWMMS
