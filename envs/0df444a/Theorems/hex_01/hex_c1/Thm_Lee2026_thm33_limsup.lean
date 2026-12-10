-- Prove2me | Theorems.hex_01.hex_c1.Thm_Lee2026_thm33_limsup
-- name    : Lee2026.thm33_limsup
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:37:51.668451+00:00
-- url     : https://prove2.me/theorems/01c14ea9-c74f-5528-bedd-310ead359a0d
-- title:
--   Theorem 3.3: $\limsup_k v_k\ge v^*-\delta(1-\hat\theta^2)/(1+\hat\theta^2)$
-- statement:
--   Let $K_k$ be convex sets containing $y^*$, $\delta>0$, $g^k\ne0$, $\|g^k\|\le\Gamma$, $v_k\le v^*$, $w^{k}=y^k+\frac{v^*+\delta-v_k}{\|g^k\|^2}g^k$, $y^{k+1}$ a nearest point of $K_k$ to $w^k$, $(y^*-y^k)'g^k\ge v^*-v_k$, $\hat\theta\in[0,1]$, and $\theta_k\ge\hat\theta$ for all large $k$. Then $\limsup_k v_k\ge v^*-\delta(1-\hat\theta^2)/(1+\hat\theta^2)$.
-- source:
--   J. Lee, Projection compensates for an overestimated Polyak target, arXiv:2612.04757v1 (2026), Theorem 3.3

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib

namespace Lee2026

open RealInnerProductSpace

theorem thm33_limsup {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : ℕ → Set F} (hK : ∀ k, Convex ℝ (K k))
    {y w g : ℕ → F} {v : ℕ → ℝ} {ys : F} {vs δ Γ θh : ℝ} (hδ : 0 < δ) (hg : ∀ k, g k ≠ 0)
    (hΓ : ∀ k, ‖g k‖ ≤ Γ) (hv : ∀ k, v k ≤ vs) (hys : ∀ k, ys ∈ K k)
    (hw : ∀ k, w k = y k + ((vs + δ - v k) / ‖g k‖ ^ 2) • g k)
    (hp : ∀ k, IsNearest (K k) (w k) (y (k + 1)))
    (hsup : ∀ k, vs - v k ≤ ⟪ys - y k, g k⟫) (hθh : θh ∈ Set.Icc (0 : ℝ) 1)
    (hθ : ∃ N, ∀ k ≥ N, θh ≤ corrRatio (y k) (w k) (y (k + 1))) :
    vs - deltaEff δ θh ≤ Filter.limsup v Filter.atTop := by sorry

end Lee2026
