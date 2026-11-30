-- Prove2me | Theorems.hex_06.hex_2c.Thm_RGGThreshold_rb_52a
-- name    : RGGThreshold.rb_52a
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:52:17.592703+00:00
-- url     : https://prove2.me/theorems/062ca67d-1519-5c8f-b554-102d46bbcfe7
-- title:
--   Probability of agreeing at vertex $v$ (Lemma 5.2(a))
-- statement:
--   For every $K>0$ there are $C>0$ and $B\in\mathbb N$ such that the following holds for all large $n$, all $p$ with $n^{-1/5}(\log n)^B\le p\le1/3$, all $d\ge\max(Cn^2p(\log n)^B,n^{12/5},n^3p^3)$, all $\tau$ with $\Pr[t\ge\tau]=p$ for $t\sim\sigma_d$ (so $\tau=c_{p,d}/\sqrt d$), every $H\in\mathcal E_w(K)$, every vertex $v$ with $v+1<n$, and every array $t$ whose first $v$ columns satisfy the projection event $\Pi_v$ (Definition 2.4, with threshold $10\sqrt{n\log n}/d$ in place of $10\sqrt{n\log d}/d$; 0-based columns, $W=W(t)$ the coordinate matrix).
--
--   Given the first $v$ columns, the events that the edge $vi$ ($i>v$) of the geometric graph agrees with $H$ are independent events in the single variable $t_{iv}\sim\sigma_{d-v}$, and
--
--   $$\prod_{i>v}\Pr\big[vi\in E(G)\Leftrightarrow vi\in E(H)\,\big|\,\text{columns}<v\big]\le e^{C(\log n)^BR_{n,d,p}}\prod_{i>v}\Phi_{v,vi},$$
--
--   with $\Phi_{v,vi}=\Phi(-z_p+\sqrt d\langle\pi_v(w_v),\pi_v(w_i)\rangle)$ if $vi\in E(H)$ and $\Phi(z_p-\sqrt d\langle\pi_v(w_v),\pi_v(w_i)\rangle)$ otherwise (the paper's bound has the smaller error $\tilde O(n^{3/2}p^{1/2}/d)\le\tilde O(R_{n,d,p})$).
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), Lemma 5.2(a), eq. (7), pp.15–18

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw

open MeasureTheory

namespace RGGThreshold

theorem rb_52a : ∀ K : ℝ, 0 < K → ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, C * (n : ℝ) ^ 2 * p * Real.log n ^ B ≤ d → (n : ℝ) ^ (12 / 5 : ℝ) ≤ d →
    (n : ℝ) ^ 3 * p ^ 3 ≤ d →
    ∀ τ : ℝ, (sphMarg d).real (Set.Ici τ) = p →
    ∀ H : SimpleGraph (Fin n), InEw K n p H →
    ∀ v : Fin n, v.val + 1 < n → ∀ t : Fin n → Fin n → ℝ, projWn d v.val (tW t) →
    ∏ i : Fin n, (if v < i then (sphMarg (d - v.val)).real (agreeI τ H v t i) else 1) ≤
      (∏ i : Fin n, if v < i then PhiS p d H v.val (tW t) v i else 1) *
        Real.exp (C * Real.log n ^ B * Rerr n d p) := by sorry

end RGGThreshold
