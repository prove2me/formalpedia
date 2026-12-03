-- Prove2me | Theorems.hex_34.hex_66.Thm_RoughSurfaceScattering_tsp_local_stability_upper
-- name    : RoughSurfaceScattering.tsp_local_stability_upper
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T06:29:29.91315+00:00
-- url     : https://prove2.me/theorems/3466cf18-24fa-5405-b19b-74038915aed7
-- title:
--   Local stability of the upper field of the TSP (Theorem 4.3, Lemma 4.1)
-- statement:
--   Under (2.2), for $x_0\in D^+$ there are $r>0$ with $\bar B_r(x_0)\subseteq D^+$ and $C$ such that every TSP solution $(z_+,z_-)$ with data $(d_1,d_2)\in BC^{1,\alpha}(\Gamma)\times BC^{0,\alpha}(\Gamma)$ satisfies, for $|x-x_0|\le r$,
--   $$|z_+(x)|+|\nabla z_+(x)|\le C\big(\|d_1\|_{1,\alpha,\Gamma}+\|d_2\|_{0,\alpha,\Gamma}\big).$$
--   Here a TSP solution is as in `IsTSPSolution` with the growth condition required only for $|x_2|\ge1$.
--   *Proof (paper).* By uniqueness (Theorem 3.3), $z_+=\mathcal D^+\varphi+\mathcal S^+\psi$ with $(\varphi,\psi)=M^{-1}(d_1,d_2)$, and $\|M^{-1}\|$ is bounded (Section 4). The kernels and their gradients are bounded uniformly for $x$ near $x_0$, at positive distance from $\Gamma$, with integrable decay (2.6).
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Theorem 4.3 and Lemma 4.1 (layer-potential solution and its bounds); kernel bounds (2.6).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

/-- Theorem 4.3 with Lemma 4.1: near a point of `D⁺` the upper field of a TSP solution and its
gradient are bounded by the Hölder norms of the data (growth condition only at infinity). -/
theorem tsp_local_stability_upper (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (x0 : R2) (hx0 : x0 ∈ Dplus f) :
    ∃ r > (0 : ℝ), Metric.closedBall x0 r ⊆ Dplus f ∧ ∃ C : ℝ,
    ∀ (d1 d2 : ℝ → ℂ) (zp zm : R2 → ℂ) (hp hm : ℝ) (Dzp Dzm : R2 → (R2 →L[ℝ] ℂ)),
      fsup f < hp → hm < finf f →
      ContDiffOn ℝ 2 zp (Dplus f) → ContDiffOn ℝ 2 zm (Dminus f) →
      IsBC1On (stripPlus f hp) zp Dzp → IsBC1On (stripMinus f hm) zm Dzm →
      IsHelmholtzOn (Dplus f) kp zp → IsHelmholtzOn (Dminus f) km zm →
      (∀ s, zp (gpt f s) - zm (gpt f s) = d1 s) →
      (∀ s, Dzp (gpt f s) (normal f s) - (μ : ℂ) * Dzm (gpt f s) (normal f s) = d2 s) →
      (∃ β C' : ℝ, (∀ x ∈ Dplus f, 1 ≤ |x 1| → |x 1| ^ β * ‖zp x‖ ≤ C') ∧
        ∀ x ∈ Dminus f, 1 ≤ |x 1| → |x 1| ^ β * ‖zm x‖ ≤ C') →
      IsUPRC (Dplus f) kp zp → IsDPRC (Dminus f) km zm →
      IsBC1AlphaGam f α d1 → IsBC0AlphaGam f α d2 →
      ∀ x ∈ Metric.closedBall x0 r,
        ‖zp x‖ ≤ C * (holderNorm1 f α d1 + holderNorm0 f α d2) ∧
        ‖fderiv ℝ zp x‖ ≤ C * (holderNorm1 f α d1 + holderNorm0 f α d2) := by sorry

end RoughSurfaceScattering
