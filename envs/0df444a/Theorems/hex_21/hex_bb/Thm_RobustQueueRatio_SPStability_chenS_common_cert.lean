-- Prove2me | Theorems.hex_21.hex_bb.Thm_RobustQueueRatio_SPStability_chenS_common_cert
-- name    : RobustQueueRatio.SPStability.chenS_common_cert
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T08:56:19.830934+00:00
-- url     : https://prove2.me/theorems/21bbc500-a97e-598a-82c2-9f7c5a04eca0
-- title:
--   Shared Chen certificate at the ends of a column segment
-- statement:
--   Let $B_1,B_2$ be real $J\times J$ matrices that agree outside column $k$, let $p\in\mathbb R^J$, and put $B(t)=tB_1+(1-t)B_2$ for $t\in[0,1]$. Assume that for every $t\in[0,1]$ the matrix $B(t)$ is invertible and $B(t)^{-1}$ is completely-$\mathcal S$. For $h\in\mathbb R^J$ and $c\in\mathbb R$ write $h[k\mapsto c]$ for the vector $h$ with its $k$-th entry replaced by $c$. A *certificate* for $(B,p)$ means a Chen certificate in workload coordinates: $\sum_i h_iy_i<0$ for every $y$ that vanishes off a nonempty set $a$ and satisfies $(By)_a=p_a$, $(By)_{a^{\mathrm c}}\ge p_{a^{\mathrm c}}$.
--
--   **Theorem (shared certificate).** If $(B_1^{-1},B_1^{-1}p)$ and $(B_2^{-1},B_2^{-1}p)$ are both Chen-$\mathcal S$, then there are $h\in\mathbb R^J$ with $h>0$ and $\kappa_1,\kappa_2>0$ such that
--
--   $$
--   h[k\mapsto\kappa_1]\ \text{is a certificate for }(B_1,p)\quad\text{and}\quad h[k\mapsto\kappa_2]\ \text{is a certificate for }(B_2,p).
--   $$
--
--   So the two endpoint Chen-$\mathcal S$ properties can be witnessed by weight vectors that agree in every coordinate except the $k$-th one, the coordinate of the column in which $B_1$ and $B_2$ differ. Combined with the lift lemma, this gives Chen-$\mathcal S$ along the whole segment $B(\lambda)$, which is Theorem 5(ii) of the source for ratio-matrix neighbours.
--
--   **Formalization Note** Certificates are in the sense of the definition `IsWorkloadChenCert`.
-- source:
--   Zhao, Gurvich & Hasenbein, A Hierarchical Approach to Robust Stability of Multiclass Queueing Networks, arXiv:2303.17746v3: Definition 5 (p. 10), Theorem 5(ii) (p. 13), Theorem 6 (p. 14), proof of Theorem 5 (pp. 27-29). Auxiliary lemma for Theorem 5(ii) (orthogonal convexity of Chen-S); the source's proof (p. 29) is only sketched.

import Mathlib
import Definitions.hex_ea.hex_61.Def_RobustQueueRatio_SPStability_ChenS
import Definitions.hex_e1.hex_9a.Def_RobustQueueRatio_SPStability_WorkloadChenCert
open Matrix

namespace RobustQueueRatio.SPStability

theorem chenS_common_cert {J : ℕ} (B₁ B₂ : Matrix (Fin J) (Fin J) ℝ) (k : Fin J)
    (hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j) (p : Fin J → ℝ)
    (hB : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      IsUnit (t • B₁ + (1 - t) • B₂).det ∧ IsCompletelyS (t • B₁ + (1 - t) • B₂)⁻¹)
    (hc₁ : IsChenS B₁⁻¹ (B₁⁻¹ *ᵥ p)) (hc₂ : IsChenS B₂⁻¹ (B₂⁻¹ *ᵥ p)) :
    ∃ h : Fin J → ℝ, (∀ j, 0 < h j) ∧ ∃ κ₁ κ₂ : ℝ, 0 < κ₁ ∧ 0 < κ₂ ∧
      IsWorkloadChenCert B₁ p (Function.update h k κ₁) ∧
      IsWorkloadChenCert B₂ p (Function.update h k κ₂) := by sorry

end RobustQueueRatio.SPStability
