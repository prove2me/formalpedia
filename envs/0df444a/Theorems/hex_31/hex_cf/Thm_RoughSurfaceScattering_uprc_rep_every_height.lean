-- Prove2me | Theorems.hex_31.hex_cf.Thm_RoughSurfaceScattering_uprc_rep_every_height
-- name    : RoughSurfaceScattering.uprc_rep_every_height
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T05:37:29.620657+00:00
-- url     : https://prove2.me/theorems/31cfbc77-ce29-52ea-ade3-50ea7fce3959
-- title:
--   UPRC solutions admit an L∞ representation at every height (Lemma 2.4, (i)⇒(iii))
-- statement:
--   Let $k>0$ and $H\in\mathbb R$. Let $v\in C^2(U_H^+)$ solve $\Delta v+k^2v=0$ in $U_H^+$, be bounded on every strip $U_H^+\setminus U_a^+$, and satisfy (2.3) at some height $h_0$ with a density in $L^\infty$. Then for every $h_1>H$ there is $\varphi\in L^\infty(\mathbb R)$ with
--   $$v(x)=2\int_{\mathbb R}\frac{\partial\Phi_k(x,y)}{\partial y_2}\Big|_{y=(t,h_1)}\varphi(t)\,dt\qquad(x\in U_{h_1}^+).$$
--   This is the implication (i)⇒(iii) of Lemma 2.4 of the paper, quoted from Chandler-Wilde and Zhang. The density is the boundary trace $v|_{\Gamma_{h_1}}$, and the identity follows from the uniqueness of the half-plane Dirichlet problem for bounded UPRC solutions.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Lemma 2.4 ((i) => (iii)), quoted from S. N. Chandler-Wilde and B. Zhang, Proc. R. Soc. Lond. A 454 (1998) 519-542.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Lemma 2.4 ((i) ⇒ (iii)) of the paper, from Chandler-Wilde and Zhang: a Helmholtz solution in
`U_H^+`, bounded on every strip and satisfying the UPRC, satisfies (2.3) at every height `h₁ > H`
with some density in `L^∞`. -/
theorem uprc_rep_every_height (k : ℝ) (hk : 0 < k) (H : ℝ) (v : R2 → ℂ)
    (hv : ContDiffOn ℝ 2 v (Uplus H)) (hH : IsHelmholtzOn (Uplus H) k v)
    (hb : ∀ a : ℝ, ∃ C : ℝ, ∀ x ∈ Uplus H, x 1 ≤ a → ‖v x‖ ≤ C)
    (hrep : ∃ (h0 : ℝ) (φ : ℝ → ℂ), MemLp φ ⊤ volume ∧
      ∀ x ∈ Uplus h0, v x = 2 * ∫ t, dPhi_dy2 k x (pt t h0) * φ t) :
    ∀ h1 : ℝ, H < h1 → ∃ φ : ℝ → ℂ, MemLp φ ⊤ volume ∧
      ∀ x ∈ Uplus h1, v x = 2 * ∫ t, dPhi_dy2 k x (pt t h1) * φ t := by sorry

end RoughSurfaceScattering
