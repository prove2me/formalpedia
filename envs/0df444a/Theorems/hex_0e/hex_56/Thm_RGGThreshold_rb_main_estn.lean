-- Prove2me | Theorems.hex_0e.hex_56.Thm_RGGThreshold_rb_main_estn
-- name    : RGGThreshold.rb_main_estn
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:44:11.120123+00:00
-- url     : https://prove2.me/theorems/0e56b9dd-5fde-533c-9cf1-ae2aba7d0e90
-- title:
--   Main estimate (Proposition 2.1, spectral-free form) with $\log n$ projection threshold
-- statement:
--   For every $K>0$ there are constants $C>0$ and $B\in\mathbb N$ such that for all large $n$, all $p$ with $n^{-1/5}(\log n)^B\le p\le 1/3$, all $d\ge \max(Cn^2p(\log n)^B, n^{12/5}, n^3p^3)$, all $\tau$ with $\Pr[t\ge\tau]=p$ for $t\sim\sigma_d$, and every graph $H\in\mathcal E_w(K)$,
--
--   $$\Pr_t\big[G_\tau(t)=H\ \wedge\ F\big]\le p^{e(H)}(1-p)^{\binom n2-e(H)}\exp\Big(\frac{\kappa_\triangle N_\triangle(H)}{\sqrt d}+\frac{\kappa_\square N_\square(H)}{d}+\frac{\kappa_\diamond N_\diamond(H)}{d}+C(\log n)^B\,n\,R_{n,d,p}\Big).$$
--
--   Here the probability is over the coordinate array $t$ (which represents $G(n,d,p)$, see the representation lemma), $F$ is the vector event of Definition 2.4 on the coordinate matrix, and $\mathcal E_w(K)$ is the pseudorandom class of Definition 2.2 without the spectral condition (iii).
--
--   Here $F$ uses the projection threshold $10\sqrt{n\log n}/d$ and truncation threshold $10\sqrt{\log d/d}$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), Proposition 2.1, p.5, and Sections 5–8

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory

namespace RGGThreshold

theorem rb_main_estn : ∀ K : ℝ, 0 < K → ∃ (C : ℝ) (B : ℕ) (N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, C * (n : ℝ) ^ 2 * p * Real.log n ^ B ≤ d → (n : ℝ) ^ (12 / 5 : ℝ) ≤ d → (n : ℝ) ^ 3 * p ^ 3 ≤ d →
    ∀ τ : ℝ, (sphMarg d).real (Set.Ici τ) = p →
    ∀ H : SimpleGraph (Fin n), InEw K n p H →
    (tLaw n d).real {t | tGraph τ t = H ∧ t ∈ eventFn n d} ≤
      RGGDetect.erWeight p H * Real.exp (fH d p H + C * Real.log n ^ B * n * Rerr n d p) := by sorry

end RGGThreshold
