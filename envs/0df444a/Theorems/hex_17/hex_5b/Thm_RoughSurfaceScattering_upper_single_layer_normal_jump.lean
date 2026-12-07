-- Prove2me | Theorems.hex_17.hex_5b.Thm_RoughSurfaceScattering_upper_single_layer_normal_jump
-- name    : RoughSurfaceScattering.upper_single_layer_normal_jump
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T08:09:19.725588+00:00
-- url     : https://prove2.me/theorems/175b3cd6-0c86-5ddb-ac7d-fbd0bf0a4860
-- title:
--   Jump relation for the normal derivative of the upper single-layer potential
-- statement:
--   Throughout, $\Gamma=\{(s,f(s))\}$ with $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, and $a<f$. $\mathcal D\varphi$ and $\mathcal S\psi$ are the double- and single-layer potentials on $\Gamma$ with kernel $G=G^{+(I)}_k(\cdot,\cdot;a)$ (`doubleLayer`/`singleLayer` with $\sigma=1$), $\varphi\in BC^{1,\alpha}(\Gamma)$, and $\psi\in BC^{0,\alpha}(\Gamma)$. For every $s$,
--   $$\partial_{n(s)}\mathcal S\psi\to-K'\psi(s)\pm\psi(s)/2\quad\text{from }D^\pm,$$
--   where $K'\psi(s)=\int_\Gamma\partial_{n'(x)}G(x,y)\,\psi(y)\,ds(y)$ is `bdryInt f (dnxGam f G) ψ s`. The sign convention is that $n=$ `normal` $=-n'$.
--
--   This is the fourth block of `upper_layer_potential_jump_regularity`.
--
--   *Proof sketch.*
--   1. This is the classical jump relation for the normal derivative of the single layer (Colton–Kress, Thm 2.19), applied to the $\Phi_k$ part of $G$; the rest of $G$ is smooth near $\Gamma$.
--   2. Hölder continuity of $\psi$ gives uniform convergence of the principal-value kernel.
--   3. Decay of $\nabla G$ controls the infinite tails (Chandler-Wilde–Ross–Zhang).
-- source:
--   S. N. Chandler-Wilde, C. R. Ross and B. Zhang, Scattering by infinite one-dimensional rough surfaces, Proc. R. Soc. Lond. A 455 (1999), Sec. 3 (layer potentials with the impedance half-plane Green's function, Thms 3.1-3.4); D. Colton and R. Kress, Integral Equation Methods in Scattering Theory, Thms 2.12, 2.13, 2.19, 2.21, 2.23; C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 4.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_single_layer_normal_jump (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    (∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ s : ℝ,
      Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x (normal f s))
        (𝓝[Dplus f] (gpt f s))
        (𝓝 (-bdryInt f (dnxGam f (Gimp k a 1)) ψ s + ψ s / 2)) ∧
      Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x (normal f s))
        (𝓝[Dminus f] (gpt f s))
        (𝓝 (-bdryInt f (dnxGam f (Gimp k a 1)) ψ s - ψ s / 2))) := by
  sorry

end RoughSurfaceScattering
