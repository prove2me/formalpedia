-- Prove2me | Theorems.hex_0f.hex_bd.Thm_RoughSurfaceScattering_singleLayer_normal_limits
-- name    : RoughSurfaceScattering.singleLayer_normal_limits
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T23:55:29.772453+00:00
-- url     : https://prove2.me/theorems/0fbdb5b2-c3c6-5f3d-8a13-3a201963021d
-- title:
--   Explicit one-sided normal-derivative limits of the impedance single-layer potential
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, $\sigma=\pm1$, and $\sigma(f(t)-a)>0$ for all $t$. Let $\psi\in BC^{0,\alpha}(\Gamma)$ and $\mathcal S\psi(x)=\int_\Gamma G_k^{\sigma(I)}(x,y;a)\psi(y)\,ds(y)$. Let $n=\nu(s)$ be the normal pointing into $D^-$, so $n=-n'$, and let $K'\psi(s)=\int_\Gamma\partial_{n'(x^*)}G(x^*,y)\psi(y)\,ds(y)$ with $x^*=(s,f(s))$. Then
--   $$\lim_{x\to x^*,\,x\in D^+}\partial_n\mathcal S\psi(x)=-K'\psi(s)+\tfrac12\psi(s),\qquad \lim_{x\to x^*,\,x\in D^-}\partial_n\mathcal S\psi(x)=-K'\psi(s)-\tfrac12\psi(s).$$
--   *Proof sketch.*
--   1. $G=\Phi_k+$ a part that is smooth near $\Gamma$, because the image line $x_2=a$ lies strictly on one side of $\Gamma$.
--   2. For $\Phi_k$, this is the classical jump relation $\partial_{n'}\mathcal S\psi_\pm=K'\psi\mp\frac12\psi$ on a $C^{1,\alpha}$ curve with Hölder density, after localisation with a cutoff (Colton–Kress Thm 3.1).
--   3. The smooth remainder and the far field contribute continuously. Multiplying by $-1$ for $n=-n'$ gives the stated limits.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4, jump relations (4.19)-(4.20) and the operator M (eq. (4.14)); classical single-layer normal-derivative jump: D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm. 3.1; hypersingular difference T_{k1}-T_{k2} with weakly singular kernel: Colton-Kress Thm. 3.2 and Sec. 3.1, and [DTS03] (Zhang, Chandler-Wilde) Section 4.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem singleLayer_normal_limits (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (haf : ∀ t, 0 < σ * (f t - a)) (ψ : ℝ → ℂ) (hψ : IsBC0AlphaGam f α ψ) (s : ℝ) :
    Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a σ ψ y) x (normal f s))
        (𝓝[Dplus f] (gpt f s))
        (𝓝 (-bdryInt f (dnxGam f (Gimp k a σ)) ψ s + ψ s / 2)) ∧
    Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a σ ψ y) x (normal f s))
        (𝓝[Dminus f] (gpt f s))
        (𝓝 (-bdryInt f (dnxGam f (Gimp k a σ)) ψ s - ψ s / 2)) := by
  sorry

end RoughSurfaceScattering
