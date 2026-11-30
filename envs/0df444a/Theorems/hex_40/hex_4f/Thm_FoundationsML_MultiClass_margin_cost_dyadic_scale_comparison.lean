-- Prove2me | Theorems.hex_40.hex_4f.Thm_FoundationsML_MultiClass_margin_cost_dyadic_scale_comparison
-- name    : FoundationsML.MultiClass.margin_cost_dyadic_scale_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:50:52.171593+00:00
-- url     : https://prove2.me/theorems/404fe975-5eb9-547f-b5d7-e6471f89ade7
-- title:
--   Dyadic discretization of the margin scale: Theorem 1 terms at $\delta_k=2^{-k}$ are dominated by the Theorem 2 terms at $\delta$ (Koltchinskii–Panchenko, proof of Theorem 2)
-- statement:
--   This is the deterministic step that derives Theorem 2 of Koltchinskii and Panchenko (a margin bound uniform over all scales $\delta\in(0,1]$) from their Theorem 1 (a bound uniform over a countable family of margin cost functions $\varphi_k$).
--
--   Let $n\ge1$, let $L,R\ge0$, and let $\varphi:\mathbb R\to\mathbb R$ be nonincreasing with $\varphi(x)=1$ for $x\le0$. Fix margins $f_1,\dots,f_n\in\mathbb R$ and a scale $\delta\in(0,1]$. Then there is an integer $k\ge1$ with
--
--   $$
--   2^{-k}<\delta\le 2^{-k+1}
--   $$
--
--   such that, with $\delta_k=2^{-k}$,
--
--   $$
--   \frac1n\sum_{i=1}^n\varphi\Big(\frac{f_i}{\delta_k}\Big)+4\,(2^kL)\,R+\sqrt{\frac{\log k}{n}}
--   \ \le\ \frac1n\sum_{i=1}^n\varphi\Big(\frac{f_i}{\delta}\Big)+\frac{8L}{\delta}R+\sqrt{\frac{\log\log_2(2/\delta)}{n}} .
--   $$
--
--   Applied with $L=L(\varphi)$ and $R=R_n(\mathcal F)$, the left-hand side is the $k$-th term of the infimum in Theorem 1 for $\varphi_k=\varphi(\cdot/\delta_k)$, whose Lipschitz constant is $2^kL(\varphi)$. The right-hand side is the $\delta$-term in Theorem 2. Taking infima, the exceptional event of Theorem 2 is contained in that of Theorem 1, so Theorem 2 inherits the bound $2e^{-2t^2}$.
--
--   **Formalization Note** The normalization $\varphi(x)=1$ for $x\le0$ is the reduction $\varphi\mapsto\varphi\wedge1$ made at the start of the proof of Theorem 1. Without it, the step $P_n\varphi(f/\delta_k)\le P_n\varphi(f/\delta)$ asserted in the proof of Theorem 2 can fail on negative margins. One example is $\varphi(x)=(1-x)\vee0$, $f=-1$, $\delta=1$, $\delta_1=\frac12$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 2, Theorem 2 and its proof, p. 8 (with the reduction phi -> phi ∧ 1 from the proof of Theorem 1, p. 6)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem margin_cost_dyadic_scale_comparison {n : ℕ} (hn : 0 < n) (L R : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R) (φ : ℝ → ℝ)
    (hφ : Antitone φ) (hφ1 : ∀ x ≤ 0, φ x = 1) (f : Fin n → ℝ) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 : ℝ)⁻¹ ^ k < δ ∧ δ ≤ 2 * (2 : ℝ)⁻¹ ^ k ∧
      (1 / n : ℝ) * ∑ i, φ (f i / (2 : ℝ)⁻¹ ^ k) + 4 * (L * 2 ^ k) * R +
          Real.sqrt (Real.log k / n) ≤
        (1 / n : ℝ) * ∑ i, φ (f i / δ) + 8 * L / δ * R +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n) := by sorry

end FoundationsML.MultiClass
