-- Prove2me | Theorems.hex_1a.hex_1b.Thm_RoughSurfaceScattering_ansatz_upper_normal_limit_exists
-- name    : RoughSurfaceScattering.ansatz_upper_normal_limit_exists
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T16:54:55.049354+00:00
-- url     : https://prove2.me/theorems/1a1b8430-21e0-5ee9-b4d4-ee2793592c68
-- title:
--   Existence of the normal-derivative limit of the upper potential at the interface
-- statement:
--   Let $f\in BC^{1,1}$, let $(k_+,k_-,\mu)$ satisfy the parameter conditions, $0<\alpha<1$, $h_-<\inf f$, $h_+>\sup f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, $s\in\mathbb R$, $x_s=(s,f(s))$, and $n=n(s)$ the unit normal at $x_s$. Let $u_+=\mathcal D^+\varphi+\mathcal S^+\psi$ (kernel $G^{+(I)}_{k_+}(\cdot,\cdot;h_-)$) and $u_-=\mu^{-1}(\mathcal D^-\varphi+\mathcal S^-\psi)$ (kernel $G^{-(I)}_{k_-}(\cdot,\cdot;h_+)$). Then $\lim_{x\to x_s,\,x\in D^+}\nabla u_+(x)\cdot n$ exists.
--   *Proof ([42, Lemma 4.4]).* For $\varphi\in BC^{1,\alpha}$ and $\psi\in BC^{0,\alpha}$, $\nabla\mathcal D\varphi$ and $\nabla\mathcal S\psi$ extend continuously from $D^+$ to $\overline{D^+}$ (Hölder-continuous gradients up to the boundary).
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (the ansatz (4.2), the boundary integral system (4.3) with operator M, and the jump relations (4.19)-(4.20) for normal derivatives), citing [42] (Zhang & Chandler-Wilde, Lemma 4.4).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

/-- Section 4 ([42, Lemma 4.4]): the normal derivative of the upper potential has a limit at `Γ` from `D^+`. -/
theorem ansatz_upper_normal_limit_exists (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (s : ℝ)
    :
    ∃ a : ℂ, Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y + singleLayer f kp hm 1 ψ y) x
        (normal f s)) (𝓝[Dplus f] (gpt f s)) (𝓝 a) := by
  sorry

end RoughSurfaceScattering
