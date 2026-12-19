-- Prove2me | Theorems.hex_1c.hex_83.Thm_ChoresWMMS_ELB_lemma56_nonroot_contradiction
-- name    : ChoresWMMS.ELB.lemma56_nonroot_contradiction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:05:02.056289+00:00
-- url     : https://prove2.me/theorems/1c8357be-d33f-5625-a071-9ca1539b16af
-- title:
--   Lemma 5.6 (nonroot): $\tau w_j<1/n_j$ and $\tau R_{j-1}<t<t+1-1/n_i$
-- statement:
--   Capacity versus cost in the nonroot case of Lemma 5.6.
--
--   Let $t\ge1$ be an integer, $\chi>0$, $W_i>0$, $n_i>1$, $n_j>0$, and let $\tau$ be a makespan with
--   $$
--   \tau<\frac{1}{\chi W_i}.
--   $$
--   Then:
--
--   1. every bin of weight $w_j=\chi W_i/n_j$ has capacity $\tau w_j<1/n_j$;
--   2. the earlier bins, of total weight $R_{j-1}=t\chi W_i$, have capacity $\tau R_{j-1}<t$;
--   3. the selected row-$i$ cost of the first $j=i+t-1$ blocks, $2-\frac1{n_i}+(j-i)=t+1-\frac1{n_i}$, exceeds $t$;
--   4. hence $\tau R_{j-1}<t+1-\frac1{n_i}$.
--
--   In Lemma 5.6 every item of the first $j$ blocks costs at least $1/n_j$ to agents of $G_i$, so by item 1 none fits into the bins of groups $j$ or later. Item 4 then says the remaining capacity is smaller than the cost to be packed, a contradiction. This proves $\tau\ge1/(\chi W_i)$ and $\mu_i\ge 1/(\chi n_i)$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Lemma 5.6, p. 14: 'For nonroot group i ≥ 2, put j = i + t − 1 ≤ K. If τ < 1/(χW_i), no item in the first j blocks fits in group j or later, because each costs at least 1/n_j while τw_j = τχW_i/n_j < 1/n_j. Earlier capacity is τR_{j−1} = τtχW_i < t. But the selected row-i cost is 2 − 1/n_i + j − i = t + 1 − 1/n_i > t.'

import Mathlib

namespace ChoresWMMS.ELB

theorem lemma56_nonroot_contradiction (t : ℕ) (τ χ Wi ni nj : ℝ) (ht : 0 < t) (hχ : 0 < χ) (hW : 0 < Wi)
    (hni : 1 < ni) (hnj : 0 < nj) (hsmall : τ < 1 / (χ * Wi)) :
    τ * (χ * Wi / nj) < 1 / nj ∧
    τ * ((t : ℝ) * χ * Wi) < t ∧
    (t : ℝ) < 2 - 1 / ni + ((t : ℝ) - 1) ∧
    τ * ((t : ℝ) * χ * Wi) < 2 - 1 / ni + ((t : ℝ) - 1) := by sorry

end ChoresWMMS.ELB
