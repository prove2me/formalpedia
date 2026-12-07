-- Prove2me | Theorems.hex_3e.hex_14.Thm_RoughSurfaceScattering_upper_ansatz_grad_boundary_limit
-- name    : RoughSurfaceScattering.upper_ansatz_grad_boundary_limit
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T01:33:36.018464+00:00
-- url     : https://prove2.me/theorems/3e145226-6162-507f-a011-402c8b3d4026
-- title:
--   Boundary limit and boundedness of the gradient of the upper layer potential on the strip
-- statement:
--   Let $f\in BC^{1,1}$, $k_+>0$, $h_-<\inf f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and $h>\sup f$. There is $g:\mathbb R\to L(\mathbb R^2,\mathbb C)$ with the following properties. Let $Du(x)=\nabla(\mathcal D\varphi+\mathcal S\psi)(x)$ for $x\in D^+$ and $Du(x)=g(x_1)$ for $x\in\Gamma$. Then $Du(x)\to g(s)$ as $x\to(s,f(s))$ within the strip $\overline{D^+}\setminus U_h^+$, and $Du$ is bounded on the strip.
--   *Proof sketch.*
--   1. Take $g(s)$ to be the limit of $\nabla(\mathcal D\varphi+\mathcal S\psi)$ from $D^+$. It exists because both layer gradients extend continuously from $D^+$ to $\Gamma$ for $C^{1,\alpha}$/$C^{0,\alpha}$ densities on a $C^{1,1}$ curve (Colton–Kress Thms 3.2–3.3).
--   2. The extended gradient is uniformly continuous up to $\Gamma$ and uniformly bounded, by uniform local estimates along $\Gamma$ and kernel decay. Hence $g$ is continuous, which gives the limit along $\Gamma$ as well.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 ([42, Lemma 4.1]: the layer potentials with densities in BC^{1,alpha} x BC^{0,alpha} are BC^1 up to Gamma); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thms. 3.2-3.3 (gradient of layer potentials extends continuously to the boundary).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_ansatz_grad_boundary_limit (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : fsup f < h) :
    ∃ g : ℝ → (R2 →L[ℝ] ℂ),
      (∀ s : ℝ, Tendsto (fun x => if f (x 0) < x 1 then
          fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y + singleLayer f kp hm 1 ψ y) x else g (x 0))
        (𝓝[stripPlus f h] (gpt f s)) (𝓝 (g s))) ∧
      ∃ C : ℝ, ∀ x ∈ stripPlus f h, ‖(if f (x 0) < x 1 then
          fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y + singleLayer f kp hm 1 ψ y) x
            else g (x 0))‖ ≤ C := by
  sorry

end RoughSurfaceScattering
