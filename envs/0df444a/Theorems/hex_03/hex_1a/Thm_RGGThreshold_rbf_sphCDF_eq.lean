-- Prove2me | Theorems.hex_03.hex_1a.Thm_RGGThreshold_rbf_sphCDF_eq
-- name    : RGGThreshold.rbf_sphCDF_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:41:12.821403+00:00
-- url     : https://prove2.me/theorems/031ac134-6711-5600-ac0e-e59f200bfae3
-- title:
--   Density of the sphere law $S_k$
-- statement:
--   Let $k\ge3$ and let $y$ be a uniform random point of the unit sphere $S^{k-1}\subset\mathbb R^k$. Write $\Psi_k(t)=\Pr[\sqrt k\,y(1)\le t]$ for the distribution function of the law $S_k$ of $\sqrt k\,y(1)$, and
--
--   $$\psi_k(t)=\frac{\Gamma(k/2)}{\sqrt{k\pi}\,\Gamma\big(\tfrac{k-1}{2}\big)}\Big(1-\frac{t^2}{k}\Big)^{\frac{k-3}{2}}\mathbf 1_{\{|t|<\sqrt k\}} .$$
--
--   Then for every real $t$,
--
--   $$\Psi_k(t)=\int_{-\infty}^t\psi_k(x)\,dx ,$$
--
--   that is, $\psi_k$ is a probability density of $S_k$.
--
--   This identifies the closed-form density used throughout the comparison of $S_k$ with the standard Gaussian (Lemmas 4.4 and 4.5 of the paper).
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), §4.2, p.13 (the law $S_k$ of $\sqrt k\,y(1)$ and its PDF $\psi_k$, used in Lemma 4.4)

import Mathlib
import Definitions.hex_0f.hex_b8.Def_RGGThreshold_sphCDF

namespace RGGThreshold

theorem rbf_sphCDF_eq (k : ℕ) (hk : 3 ≤ k) (t : ℝ) :
    sphCDF k t = ∫ x in Set.Iic t, sphPDF k x := by sorry

end RGGThreshold
