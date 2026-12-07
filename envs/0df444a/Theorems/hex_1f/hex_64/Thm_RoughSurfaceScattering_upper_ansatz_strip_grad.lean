-- Prove2me | Theorems.hex_1f.hex_64.Thm_RoughSurfaceScattering_upper_ansatz_strip_grad
-- name    : RoughSurfaceScattering.upper_ansatz_strip_grad
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T00:23:51.031788+00:00
-- url     : https://prove2.me/theorems/1f64bbf5-47bd-545e-ab32-a52a13d6d3d6
-- title:
--   Bounded continuous extension of the gradient of the upper ansatz to the strip
-- statement:
--   Same setting as `upper_ansatz_strip_value`. There is $Du$, continuous and bounded on $\overline{D^+}\setminus U_h^+$, such that $Du(x)=\nabla(\mathcal D\varphi+\mathcal S\psi)(x)$ for every $x\in D^+$ with $x_2<h$.
--   *Proof sketch.*
--   1. In $D^+$ take $Du=\nabla(\mathcal D\varphi+\mathcal S\psi)$. It is bounded by the kernel decay away from $\Gamma$ and the uniform local estimates near $\Gamma$.
--   2. For $\varphi\in C^{1,\alpha}$ and $\psi\in C^{0,\alpha}$ on a $C^{1,1}$ curve, the gradients of the double and single layers extend continuously from $D^+$ to $\Gamma$ (Colton–Kress Thms 3.2–3.3; the normal component by the jump relations, the tangential one by integrating by parts in the double layer).
--   3. Define $Du$ on $\Gamma$ as this limit.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (the ansatz u_+ = (D+S) in D^+ belongs to BC^1 of the strip, by [42, Lemma 4.1] / [DTS03]); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thms. 3.1-3.3 (layer potentials with Hölder densities are C^1 up to the boundary).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_ansatz_strip_grad (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : fsup f < h) :
    ∃ Dup : R2 → (R2 →L[ℝ] ℂ), ContinuousOn Dup (stripPlus f h) ∧
      (∃ C : ℝ, ∀ x ∈ stripPlus f h, ‖Dup x‖ ≤ C) ∧
      ∀ x ∈ Dplus f, x 1 < h →
        Dup x = fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y + singleLayer f kp hm 1 ψ y) x := by
  sorry

end RoughSurfaceScattering
