-- Prove2me | Theorems.hex_11.hex_18.Thm_ChoresWMMS_refined_bound_subtraction
-- name    : ChoresWMMS.refined_bound_subtraction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:43:01.262024+00:00
-- url     : https://prove2.me/theorems/1118f56b-7be4-5b2b-90f0-fb7c718e6052
-- title:
--   Bound (1): items of $\Phi_{i_1}\cap\Phi_{i_2}$ given to $a_{i_1}$ satisfy $v_{i_2}-v_{i_1}\ge v_{i_1}$
-- statement:
--   This is the "safe subtraction" step behind the refined upper bound (1) in Section 4.2.
--
--   Let $(N,M,w,v)$ be a canonical instance and consider a run of Algorithm 1. For each group $r$, let $a_r$ be the agent of $G_r$ who becomes inactive last, and let $\Phi_r=[d_r+1,f_r]$ be her life window. Let $1\le i_1<i_2\le k$, and let $S$ be a set of items, each lying in $\Phi_{i_1}\cap\Phi_{i_2}$ and allocated to $a_{i_1}$. Then:
--
--   1. for every $e\in S$, $v_{i_2}(e)-v_{i_1}(e)\ge v_{i_1}(e)$;
--   2. summed over $S$, $v_{i_2}(S)-v_{i_1}(S)\ge v_{i_1}(S)$, i.e.
--   $$2\,v_{i_1}(S)\;\le\;v_{i_2}(S).$$
--
--   The crude bound $\mathrm{sc}^{h-1}(N)\le v_{r_1}([1,d_{r_2}])+\dots+v_{r_t}([d_{r_t}+1,h-1])$ charges such an item at the later delegate's cost $v_{i_2}(e)$, while the algorithm actually paid $v_{i_1}(e)$. The paper observes that "$v_{r_i}(e_j)\le\frac12 v_{r_{i'}}(e_j)$. Therefore, we can safely subtract $v_{r_{i'}}(e_j)-v_{r_i}(e_j)\ge v_{r_i}(e_j)$ from the upper bound and maintain the inequality". Summing these savings gives the quantities $Y_i$ in the refined bound (1).
--
--   **Formalization Note** Delegates are `del r` with `IsLastToExit`, and life windows are `lifeWindow I own del r`. The pointwise inequality $2v_{i_1}(e)\le v_{i_2}(e)$ is the platform theorem `ChoresWMMS.claim_3`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, p. 11: 'Then, in the above upper bound, the social cost increased by allocating e_j is estimated as v_{r_{i'}}(e_j) with i' > i while it should be v_{r_i}(e_j). Due to the construction of the canonical instance, v_{r_i}(e_j) <= 1/2 v_{r_{i'}}(e_j). Therefore, we can safely subtract v_{r_{i'}}(e_j) - v_{r_i}(e_j) >= v_{r_i}(e_j) from the upper bound and maintain the inequality'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem refined_bound_subtraction {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (del : ℕ → Fin n) (hdel : IsLastToExit I own del)
    (i₁ i₂ : ℕ) (h1 : 1 ≤ i₁) (h12 : i₁ < i₂) (h2 : i₂ ≤ numGroups I)
    (S : Finset (Fin m))
    (hS : ∀ e ∈ S, e ∈ lifeWindow I own del i₁ ∧ e ∈ lifeWindow I own del i₂ ∧
      own e = some (del i₁)) :
    (∀ e ∈ S, I.v (del i₁) e ≤ I.v (del i₂) e - I.v (del i₁) e) ∧
    I.cost (del i₁) S ≤ I.cost (del i₂) S - I.cost (del i₁) S ∧
    2 * I.cost (del i₁) S ≤ I.cost (del i₂) S := by sorry

end ChoresWMMS
