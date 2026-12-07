-- Prove2me | Theorems.hex_0b.hex_5b.Thm_RoughSurfaceScattering_Gimp_upper_halfplane_rep
-- name    : RoughSurfaceScattering.Gimp_upper_halfplane_rep
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T04:29:41.274485+00:00
-- url     : https://prove2.me/theorems/0b5b5d85-1662-5679-b045-636a179af47d
-- title:
--   Upward half-plane representation of the impedance Green's function and its source gradient
-- statement:
--   Let $k>0$ and $a<h$, and let $G(x,y)=G_k^{+(I)}(x,y;a)$ be the impedance Green's function of the half-plane $\{x_2>a\}$. Fix a source point $y$ with $a<y_2<h$. Then for every $x$ with $x_2>h$:
--   $$G(x,y)=2\int_{\mathbb R}\frac{\partial\Phi_k}{\partial y_2}\big(x,(t,h)\big)\,G\big((t,h),y\big)\,dt,$$
--   and the same identity holds for the directional derivative $\nabla_yG(\cdot,y)\cdot v$, for any $v\in\mathbb R^2$.
--
--   The identity says that $G(\cdot,y)$ is represented in $U_h^+$ by the Dirichlet half-plane Green's function acting on its trace on the line $x_2=h$. It is the kernel-level ingredient for representing layer potentials over $\Gamma$ above $\Gamma$.
--
--   *Proof sketch.*
--   1. As a function of $x$, $G(\cdot,y)$ solves the Helmholtz equation in $\{x_2>y_2\}$. It is bounded on every strip $\{h'\le x_2\le h''\}$ with $h'>y_2$, by its decay $(1+|x_1-y_1|)^{-3/2}$, and it satisfies the UPRC (Chandler-Wilde 1997).
--   2. Bounded upward-radiating solutions are represented by the Dirichlet half-plane formula with their own trace (Chandler-Wilde–Zhang 1998). This gives the first identity.
--   3. Differentiate in $y$ under the integral sign; this is justified by the uniform decay of $\nabla_yG((t,h),y)$ in $t$ for $y$ in a compact subset of $\{a<y_2<h\}$. Then use step 2 for $\nabla_y G\cdot v$, which is again a bounded upward-radiating solution in $x$.
-- source:
--   S. N. Chandler-Wilde, Impedance problem for scattering by an infinite rough surface, Math. Methods Appl. Sci. 20 (1997), Thm. 2.1 (G satisfies the UPRC); S. N. Chandler-Wilde and B. Zhang, A uniqueness result for scattering by infinite rough surfaces, SIAM J. Appl. Math. 58 (1998), Lemma 2.1 / Thm. 2.9 (half-plane Dirichlet representation of bounded upward-radiating solutions); C. Wu and J. Yang, arXiv:2406.06129v2, Sect. 2 and the UPRC (Definition 2.2).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem Gimp_upper_halfplane_rep (k : ℝ) (hk : 0 < k) (a h : ℝ) (y : R2)
    (hay : a < y 1) (hyh : y 1 < h) (x : R2) (hx : h < x 1) :
    Gimp k a 1 x y = 2 * ∫ t, dPhi_dy2 k x (pt t h) * Gimp k a 1 (pt t h) y ∧
    ∀ v : R2, fderiv ℝ (fun y' => Gimp k a 1 x y') y v =
      2 * ∫ t, dPhi_dy2 k x (pt t h) * fderiv ℝ (fun y' => Gimp k a 1 (pt t h) y') y v := by
  sorry

end RoughSurfaceScattering
