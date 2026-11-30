-- Prove2me | Theorems.hex_3a.hex_b7.Thm_RGGThreshold_rbf52_zp
-- name    : RGGThreshold.rbf52_zp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:21:05.483998+00:00
-- url     : https://prove2.me/theorems/3ab7d330-4011-5eee-8ea3-f2cde6a0a592
-- title:
--   Elementary bounds on the Gaussian quantile $z_p$ and $a=\phi(z_p)$
-- statement:
--   Let $\Phi$ and $\phi$ be the standard Gaussian distribution function and density, $\lambda=\phi/\Phi$, $z_p=\Phi^{-1}(1-p)$ and $a=\phi(z_p)$. For every $p\in(0,1/3]$,
--
--   1. $z_p\ge 1/4$;
--   2. $z_p\le 1+\sqrt{2\log(1/p)}$;
--   3. $a\le (z_p+1)\,p$;
--   4. $\lambda(-z_p)=a/p$ and $\lambda(z_p)=a/(1-p)$.
--
--   These are the facts about $z_p$ and $a$ used to control the error terms in the proof of Lemma 5.2(a): the edge weights $\lambda_{ij}\in\{a/p,-a/(1-p)\}$ coincide with $\pm\lambda(\mp z_p)$, and $a/p=O(\sqrt{\log(1/p)})$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), §2.1, p.4 and §4.2, pp.12–13 ($z_p$, $a=\phi(z_p)$, $\lambda=\phi/\Phi$; Lemma 4.5)

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn

namespace RGGThreshold

theorem rbf52_zp (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) :
    1 / 4 ≤ zp p ∧ zp p ≤ 1 + Real.sqrt (2 * Real.log (1 / p)) ∧
    aCoef p ≤ (zp p + 1) * p ∧ millsLam (-zp p) = aCoef p / p ∧
    millsLam (zp p) = aCoef p / (1 - p) := by sorry

end RGGThreshold
