-- Prove2me | Theorems.hex_32.hex_a6.Thm_ChoresWMMS_lemma_1_active_set_nonempty
-- name    : ChoresWMMS.lemma_1_active_set_nonempty
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:09:40.399021+00:00
-- url     : https://prove2.me/theorems/32a64c5a-1362-59c7-8dcb-271078f96b25
-- title:
--   Lemma 1 from Claim 5: $L_p\le h-1$ and $\mathrm{sc}^{h-1}(N)<3\sum_{q\le p}W_q$ imply $N_h\neq\emptyset$
-- statement:
--   This is the reduction of Lemma 1 to Claim 5 stated at the start of the proof of Lemma 1 (Section 4.2, p. 10): "By Claim 1, every agent $a_{i,j}$ in $G_1\cup\dots\cup G_p$ has value no greater than $w_i$ for item $e_h$. If $\mathrm{sc}^{h-1}(N)<3W_1+\dots+3W_p$, then at least one agent in $G_1\cup\dots\cup G_p$ can still receive $e_h$. Hence $N_h\neq\emptyset$."
--
--   Let $I$ be a canonical instance, and consider any partial assignment of items to agents, as produced by Algorithm 1. Let $e_h$ be an item and $1\le p\le k$ a group index with
--   $$
--   L_p\le h-1 ,
--   $$
--   where $L_p=(W_1+\dots+W_{p-1})/w_p$. Suppose the total cost of the agents after round $h-1$ satisfies
--   $$
--   \mathrm{sc}^{h-1}(N)<3W_1+\dots+3W_p .
--   $$
--   Then some agent of $G_1\cup\dots\cup G_p$ is active in round $h$, i.e. has not exited and has $v_a(e_h)\le w_a$. In particular the active set $N_h$ is nonempty.
--
--   Combined with Claim 5, which asserts the hypothesis on $\mathrm{sc}^{h-1}(N)$ for the first unallocated item, this yields Lemma 1.
--
--   **Formalization Note** The item $e_h$ is `e : Fin m` with $h=$ `e.val + 1`. The assignment after round $h-1$ is encoded by `own`, $\mathrm{sc}^{h-1}(N)$ is `socialCost I own e.val univ`, and $N_h$ is `activeSet I own e`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2 (Proof of Lemma 1), p. 10: 'Suppose that e_h is the first unallocated item. Denote by p the largest group index such that L_p <= h - 1. By Claim 1, every agent a_{i,j} in G_1 u ... u G_p has value no greater than w_i for item e_h. If sc^{h-1}(N) < 3W_1 + ... + 3W_p, then at least one agent in G_1 u ... u G_p can still receive e_h. Hence N_h != emptyset, contradicting the choice of e_h.'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem lemma_1_active_set_nonempty {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m))
    (hI : IsCanonical I) (own : Fin m → Option (Fin n)) (e : Fin m) (p : ℕ)
    (hp1 : 1 ≤ p) (hpk : p ≤ numGroups I) (hLp : threshold I p ≤ (e.val : ℝ))
    (hsc : socialCost I own e.val univ < ∑ r ∈ Icc 1 p, 3 * groupTotal I r) :
    (∃ a ∈ agentsInGroups I 1 (p + 1), a ∈ activeSet I own e) ∧
      (activeSet I own e).Nonempty := by sorry

end ChoresWMMS
