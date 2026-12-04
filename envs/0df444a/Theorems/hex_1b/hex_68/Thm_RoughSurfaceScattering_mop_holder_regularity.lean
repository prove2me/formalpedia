-- Prove2me | Theorems.hex_1b.hex_68.Thm_RoughSurfaceScattering_mop_holder_regularity
-- name    : RoughSurfaceScattering.mop_holder_regularity
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T14:43:14.532859+00:00
-- url     : https://prove2.me/theorems/1b6850ab-5e42-5c79-93e6-1c650a5857d9
-- title:
--   Hoelder regularity estimate for solutions of the boundary integral equation
-- statement:
--   Under the same assumptions, there is $C$ such that for all $\varphi\in BC^{1,\alpha}(\Gamma)$ and $\psi\in BC^{0,\alpha}(\Gamma)$,
--   $$\|\varphi\|_{1,\alpha,\Gamma}+\|\psi\|_{0,\alpha,\Gamma}\le C\big(\|\varphi\|_{\infty,\Gamma}+\|\psi\|_{\infty,\Gamma}+\|g_1\|_{1,\alpha,\Gamma}+\|g_2\|_{0,\alpha,\Gamma}\big),\qquad (g_1,g_2)=M(\varphi,\psi).$$
--   *Proof (paper).* This is Lemma 4.1 ([42, Lemma 4.5]) in quantitative form. Write $M=D+K$, where $D$ is the invertible diagonal part $\big(\frac{1+\mu}{2\mu}I,\ I\big)$ and $K$ collects the integral operators. By [42, Lemma 4.1-4.4], $K$ maps $[BC(\Gamma)]^2$ boundedly into $BC^{1,\alpha}\times BC^{0,\alpha}$ (for $T^--T^+$ and $K'$ the kernels are only weakly singular, so one uses a bootstrap in $\beta<\alpha$). Hence $(\varphi,\psi)=D^{-1}\big((g_1,g_2)-K(\varphi,\psi)\big)$ obeys the estimate.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Lemma 4.1 (= [42, Lemma 4.5], Zhang & Chandler-Wilde): solutions of (4.3) with Hoelder data are Hoelder continuous, with the corresponding estimate.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Lemma 4.1 ([42, Lemma 4.5]) with its estimate: the Hölder norms of a solution `(φ, ψ)` of
`M(φ, ψ) = (g₁, g₂)` are controlled by its sup norms and the Hölder norms of the data. -/
theorem mop_holder_regularity (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp) :
    ∃ C : ℝ, ∀ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ → IsBC0AlphaGam f α ψ →
      holderNorm1 f α φ + holderNorm0 f α ψ ≤
        C * (supNormGam φ + supNormGam ψ + holderNorm1 f α (Mop f kp km μ hm hp φ ψ).1 +
          holderNorm0 f α (Mop f kp km μ hm hp φ ψ).2) := by
  sorry

end RoughSurfaceScattering
