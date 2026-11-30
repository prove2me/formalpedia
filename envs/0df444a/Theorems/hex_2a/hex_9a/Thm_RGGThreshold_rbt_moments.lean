-- Prove2me | Theorems.hex_2a.hex_9a.Thm_RGGThreshold_rbt_moments
-- name    : RGGThreshold.rbt_moments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:10:19.533818+00:00
-- url     : https://prove2.me/theorems/2a9a032f-14e0-53ee-91ce-592c95c95f3c
-- title:
--   Moments of the revealed coordinates in Setup ($\star$) (Prop. 6.1)
-- statement:
--   Fix $K>0$. There are $C,B,N$ such that for $n\ge N$, $n^{-1/5}(\log n)^B\le p\le 1/3$, $d\ge\max\{Cn^2p(\log n)^B,n^{12/5}\}$, $\tau$ with $\mathbb P[\text{first coordinate of a uniform point of }S^{d-1}\ge\tau]=p$, every $H$ in the weak pseudorandom class $\mathcal E_w(K)$, every column $v$ with $v+1<n$ and every array $t$ whose coordinate matrix $W$ satisfies the projection event $\Pi_v$ (threshold $10\sqrt{n\log n}/d$), every conditioning event of Setup $(\star)$ has positive probability, and for every $i>v$ the truncated revealed coordinate $u_i=x_i\mathbf 1\{|x_i|\le10\sqrt{\log d/d}\}$, $x_i=t_{iv}r_i(v)$, satisfies
--
--   $$\Big|\mathbb E u_i-\frac{\lambda_{vi}}{\sqrt d}-\lambda_{vi}(z_p-\lambda_{vi})\langle\pi_v(w_i),\pi_v(w_v)\rangle\Big|\le \frac{C(\log n)^B(\log d)^B\,n}{d^{3/2}},$$
--
--   $$\Big|\mathbb E u_i^2-\frac{1+z_p\lambda_{vi}}{d}\Big|\le\frac{C(\log n)^B(\log d)^B\sqrt n}{d^{3/2}},\qquad \mathbb E u_i^4\le\frac{C(\log n)^B}{d^2}.$$
--
--   Here $\lambda_{vi}=a/p$ if $vi\in E(H)$ and $-a/(1-p)$ otherwise, $a=\phi(z_p)$. This is Proposition 6.1 of the source (with the second moment written as $\mathbb E g_i^2=(1+z_p\lambda_{vi})/d$ for the truncated Gaussian $g_i$), together with a fourth-moment bound.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), Proposition 6.1 (eqs. (11), (12)), pp.20–21; Setup (⋆), p.20

import Mathlib
import Definitions.hex_2c.hex_44.Def_RGGThreshold_rbt

open MeasureTheory

namespace RGGThreshold

theorem rbt_moments : ∀ K : ℝ, 0 < K → ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, C * (n : ℝ) ^ 2 * p * Real.log n ^ B ≤ d → (n : ℝ) ^ (12 / 5 : ℝ) ≤ d →
    ∀ τ : ℝ, (sphMarg d).real (Set.Ici τ) = p →
    ∀ H : SimpleGraph (Fin n), InEw K n p H →
    ∀ v : Fin n, v.val + 1 < n → ∀ t : Fin n → Fin n → ℝ, projWn d v.val (tW t) →
    (∀ i : Fin n, v < i → sphMarg (d - v.val) (agreeI τ H v t i) ≠ 0) ∧
    ∀ i : Fin n, v < i →
      |∫ u, xtr d t v u i ∂(starLaw n d τ H v t) -
          (lam p H v i / Real.sqrt d + lam p H v i * (zp p - lam p H v i) * ipUpTo v.val (tW t) i v)| ≤
        C * Real.log n ^ B * Real.log d ^ B * n / (d * Real.sqrt d) ∧
      |∫ u, xtr d t v u i ^ 2 ∂(starLaw n d τ H v t) - (1 + zp p * lam p H v i) / d| ≤
        C * Real.log n ^ B * Real.log d ^ B * Real.sqrt n / (d * Real.sqrt d) ∧
      ∫ u, xtr d t v u i ^ 4 ∂(starLaw n d τ H v t) ≤ C * Real.log n ^ B / (d : ℝ) ^ 2 := by sorry

end RGGThreshold
