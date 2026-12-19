-- Prove2me | Theorems.hex_1c.hex_88.Thm_ChoresWMMS_ELB_lemma56_capacity_identities
-- name    : ChoresWMMS.ELB.lemma56_capacity_identities
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:45:18.809474+00:00
-- url     : https://prove2.me/theorems/1c8884d6-3d77-5713-a6ea-0dda97975e27
-- title:
--   Lemma 5.6 capacities: $w_{a+t-1}=\chi W_a/n_{a+t-1}$, $R=t\chi W_a$
-- statement:
--   Bin capacities used in the WMMS lower bounds of Lemma 5.6.
--
--   In the lower-bound instance $I_{t,K}$ ($t\ge1$), let $g=1+1/t$, $\chi=g^{t-1}$, and let $W_a=g^{a-1}$ be the total weight of the nonroot group $G_a$ ($a\ge1$, 0-indexed, $n_a=2^a$ members). Fix $a\ge1$ and put $b=a+t-1$. Then every agent of group $G_b$ has weight
--   $$
--   w_b=\frac{\chi\,W_a}{n_b},
--   $$
--   and the groups before $G_b$ have total weight
--   $$
--   R_{b}:=\sum_{c<b}W_c=t\,\chi\,W_a .
--   $$
--
--   These are the identities "$\tau w_j=\tau\chi W_i/n_j$" and "$\tau R_{j-1}=\tau t\chi W_i$" in the proof of Lemma 5.6 (paper indices $i=a+1$, $j=i+t-1$). The case $a=1$ ($W_1=1$, $b=t$) gives the root-group identities $w_{t+1}=\chi/n_{t+1}$ and $R_t=t\chi$ in paper indexing. A makespan $\tau<1/(\chi W_i)$ therefore leaves every bin of group $j$ or later too small for a chore of the first $j$ blocks, and the earlier bins too small for their total cost.
--
--   **Formalization Note** Groups are 0-indexed (the root is group $0$, weight $t$); `weight t x` is the weight of agent $x$, and $R_b$ sums `weight` over all agents of groups $c<b$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 5.3, proof of Lemma 5.6, p. 14: 'Every bin in group j or later has capacity at most τw_j = τχ/n_j < 1/n_j ... earlier bins, of total capacity τR_{j−1} = τtχ < t' and 'put j = i + t − 1 ≤ K. If τ < 1/(χW_i), ... τw_j = τχW_i/n_j < 1/n_j. Earlier capacity is τR_{j−1} = τtχW_i < t'

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

namespace ChoresWMMS.ELB

open Finset

theorem lemma56_capacity_identities (t : ℕ) (ht : 1 ≤ t) (K : ℕ) (a : ℕ) (ha : 1 ≤ a) (x : Node K)
    (hx : (x.1 : ℕ) = a + t - 1) :
    weight t x = g t ^ (t - 1) * g t ^ (a - 1) / 2 ^ (a + t - 1) ∧
      ∑ y ∈ univ.filter (fun y : Node K => (y.1 : ℕ) < a + t - 1), weight t y =
        t * (g t ^ (t - 1) * g t ^ (a - 1)) := by sorry

end ChoresWMMS.ELB
