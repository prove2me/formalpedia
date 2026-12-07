-- Prove2me | Theorems.hex_0c.hex_c3.Thm_RoughSurfaceScattering_ansatz_normal_limits_identify
-- name    : RoughSurfaceScattering.ansatz_normal_limits_identify
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T16:54:56.056743+00:00
-- url     : https://prove2.me/theorems/0cc38e47-3f27-5842-bbf6-9a8e03db17fc
-- title:
--   Identification of the one-sided normal limits with the second component of M
-- statement:
--   Let $f\in BC^{1,1}$, let $(k_+,k_-,\mu)$ satisfy the parameter conditions, $0<\alpha<1$, $h_-<\inf f$, $h_+>\sup f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, $s\in\mathbb R$, $x_s=(s,f(s))$, and $n=n(s)$ the unit normal at $x_s$. Let $u_+=\mathcal D^+\varphi+\mathcal S^+\psi$ (kernel $G^{+(I)}_{k_+}(\cdot,\cdot;h_-)$) and $u_-=\mu^{-1}(\mathcal D^-\varphi+\mathcal S^-\psi)$ (kernel $G^{-(I)}_{k_-}(\cdot,\cdot;h_+)$). If $a=\lim_{x\to x_s,x\in D^+}\nabla u_+(x)\cdot n$ and $b=\lim_{x\to x_s,x\in D^-}\nabla u_-(x)\cdot n$, then $a-\mu b=(M(\varphi,\psi))_2(s)$. In other words,
--   $$a-\mu b=\int_\Gamma\partial_{n(x)}\partial_{n(y)}\big(G^-_{k_-}-G^+_{k_+}\big)\varphi\,ds+\int_\Gamma\partial_{n(x)}G^-_{k_-}\psi\,ds-\int_\Gamma\partial_{n(x)}G^+_{k_+}\psi\,ds+\psi(s).$$
--   *Proof (paper, (4.19)–(4.20)).* The normal derivative of the double layer is continuous across $\Gamma$. Its hypersingular parts combine into the integrable kernel $\partial_{n(x)}\partial_{n(y)}(G^--G^+)$. The normal derivative of the single layer jumps by $\mp\psi/2$ on each side, and the two jumps add to $\psi(s)$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (the ansatz (4.2), the boundary integral system (4.3) with operator M, and the jump relations (4.19)-(4.20) for normal derivatives), citing [42] (Zhang & Chandler-Wilde, Lemma 4.4).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

/-- Section 4, jump relations (4.19)–(4.20): the two one-sided normal limits combine to the second component of `M`. -/
theorem ansatz_normal_limits_identify (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (s : ℝ)
    (a b : ℂ)
    (ha : Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y + singleLayer f kp hm 1 ψ y) x
        (normal f s)) (𝓝[Dplus f] (gpt f s)) (𝓝 a))
    (hb : Tendsto (fun x => fderiv ℝ (fun y => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ y +
        singleLayer f km hp (-1) ψ y)) x (normal f s)) (𝓝[Dminus f] (gpt f s)) (𝓝 b)) :
    a - (μ : ℂ) * b = (Mop f kp km μ hm hp φ ψ).2 s := by
  sorry

end RoughSurfaceScattering
