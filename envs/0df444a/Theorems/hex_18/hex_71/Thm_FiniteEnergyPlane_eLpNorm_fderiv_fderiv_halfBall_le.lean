-- Prove2me | Theorems.hex_18.hex_71.Thm_FiniteEnergyPlane_eLpNorm_fderiv_fderiv_halfBall_le
-- name    : FiniteEnergyPlane.eLpNorm_fderiv_fderiv_halfBall_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T11:38:00.153483+00:00
-- url     : https://prove2.me/theorems/18711c5b-9f8a-54b9-a94a-417f571cd935
-- title:
--   Explicit local L^p bound on second derivatives on a half-ball at a totally real boundary
-- statement:
--   Let $p>2$, let $E$ be a finite-dimensional real vector space, $L\subseteq E$ a linear subspace, $J_0:E\to E$ linear, and $C_F,C_K\ge0$. Write $H=\{z\in\mathbb C:\operatorname{Im}z>0\}$. Assume:
--
--   * **(F)** every compactly supported $\xi:\mathbb C\to E$, continuous on $\{\operatorname{Im}z\ge0\}$, $C^1$ on $H$, with $\xi(x)\in L$ for real $x$ and $\xi_s,\xi_t\in L^p(H)$, satisfies $\|\xi_s\|_{L^p(H)}+\|\xi_t\|_{L^p(H)}\le C_F\|\xi_s+J_0\xi_t\|_{L^p(H)}$;
--   * **(K)** for all real $c$, $\rho>0$ and every $\xi$ continuous on $\{\operatorname{Im}z\ge0\}$, $C^1$ on $H$, with $\operatorname{tsupport}\xi\subseteq B(c,\rho)$ and $\xi_s,\xi_t\in L^p(H)$, one has $\|\xi(z)\|\le C_K\rho^{1-2/p}(\|\xi_s\|_{L^p(H)}+\|\xi_t\|_{L^p(H)})$ for $\operatorname{Im}z\ge0$.
--
--   Let $x_0\in\mathbb R$, $r>0$, $V=B(x_0,r)\cap H$. Let $u:\mathbb C\to E$ be $C^\infty$ on $B(x_0,r)\cap\{\operatorname{Im}z\ge0\}$ (up to the real axis) with $u(x)\in L$ for real $x\in B(x_0,r)$. Let $J_c$ be a smooth almost complex structure on an open $O\subseteq E$ with $u(V)\subseteq O$ and $u$ $J_c$-holomorphic on $V$. Let $\beta$ be a real $C^\infty$ function with $\operatorname{tsupport}\beta\subseteq B(x_0,r)$, $\beta=1$ on $B(x_0,r/2)$ and $\|D\beta\|\le B_\beta$. Suppose $\eta,\Lambda,A,M\ge0$ with $\|J_0-J_c(u)\|\le\eta$ and $\|DJ_c(u)\|\le\Lambda$ on $V$, $\|J_0\|\le A$, $\|Du\|_{L^p(V)}\le M$, and
--   $$C_F\eta\le\tfrac14,\qquad C_F\Lambda C_Kr^{1-2/p}M\le\tfrac14.$$
--   Then
--   $$\|D^2u\|_{L^p(B(x_0,r/2)\cap H)}\le 4C_F B_\beta(1+A+\eta)M\,\big(1+A+\eta+\Lambda C_Kr^{1-2/p}M\big).$$
--
--   Role: the explicit local estimate behind uniform $W^{2,p}$ bounds up to a totally real boundary for sequences of pseudoholomorphic half-disks; all constants are explicit, so they can be made uniform along a sequence. It is the boundary counterpart of `JHolomorphic.eLpNorm_fderiv_fderiv_ball_le`.
--
--   **Formalization Note** $H$ is `{z : ℂ | 0 < z.im}`; $\xi_s$ is `fderiv ℝ ξ z 1` and $\xi_t$ is `fderiv ℝ ξ z Complex.I`; $L^p(H)$ norms are `eLpNorm … (ENNReal.ofReal p) (volume.restrict H)`. $Du$, $D^2u$ are `fderiv ℝ u`, `fderiv ℝ (fderiv ℝ u)` (on the open half-ball they agree with derivatives within the closed one); almost complex structure and holomorphy are `JHolomorphic.IsAlmostComplexOn Jc O` and `JHolomorphic.IsJHolomorphicOn Jc V u`; the sup bound (K) uses the extended norm `‖ξ z‖ₑ` and the factor `ENNReal.ofReal (CK * ρ ^ (1 - 2 / p))`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), §4; D. McDuff and D. Salamon, J-holomorphic Curves and Symplectic Topology, Appendix B.4

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Explicit local `L^p` bound on second derivatives on a half-ball at a totally real boundary,
`p > 2`. Assume the half-plane estimate for `∂ₛ + J₀ ∂ₜ` with constant `CF` (boundary subspace `L`)
and the half-plane sup bound with constant `CK`. Let `u` be `C^∞` on `B(x₀, r) ∩ {Im z ≥ 0}`
(`x₀` real), `Jc`-holomorphic on `V = B(x₀, r) ∩ {Im z > 0}` with values in `O`, `u(x) ∈ L` for real
`x`, and let `β` be a cutoff with `tsupport β ⊆ B(x₀, r)`, `β = 1` on `B(x₀, r/2)`, `‖Dβ‖ ≤ Bβ`.
If `‖J₀ - Jc(u)‖ ≤ η`, `‖DJc(u)‖ ≤ Λ` on `V`, `‖J₀‖ ≤ A`, `‖Du‖_{L^p(V)} ≤ M`, `CF η ≤ 1/4` and
`CF Λ CK r^{1-2/p} M ≤ 1/4`, then `‖D²u‖_{L^p(B(x₀, r/2) ∩ {Im z > 0})}` is bounded by
`4 CF Bβ (1 + A + η) M (1 + A + η + Λ CK r^{1-2/p} M)`. -/
theorem eLpNorm_fderiv_fderiv_halfBall_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p) (CF CK : ℝ) (hCF : 0 ≤ CF)
    (hCK : 0 ≤ CK) (L : Submodule ℝ E) (J₀ : E →L[ℝ] E)
    (hF : ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal CF * eLpNorm (fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}))
    (hK : ∀ (c ρ : ℝ), 0 < ρ → ∀ ξ : ℂ → E, ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → tsupport ξ ⊆ ball (c : ℂ) ρ →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      ∀ z : ℂ, 0 ≤ z.im → ‖ξ z‖ₑ ≤ ENNReal.ofReal (CK * ρ ^ (1 - 2 / p)) *
        (eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im})))
    (x₀ r : ℝ) (hr : 0 < r) (u : ℂ → E)
    (hu : ContDiffOn ℝ ∞ u (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}))
    (huL : ∀ x : ℝ, (x : ℂ) ∈ ball (x₀ : ℂ) r → u x ∈ L)
    (Jc : E → E →L[ℝ] E) (O : Set E) (hJc : JHolomorphic.IsAlmostComplexOn Jc O)
    (huO : Set.MapsTo u (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}) O)
    (hhol : JHolomorphic.IsJHolomorphicOn Jc (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}) u)
    (β : ℂ → ℝ) (hβ : ContDiff ℝ ∞ β) (hβs : tsupport β ⊆ ball (x₀ : ℂ) r)
    (hβ1 : ∀ z ∈ ball (x₀ : ℂ) (r / 2), β z = 1) (Bβ : ℝ) (hBβ : ∀ z, ‖fderiv ℝ β z‖ ≤ Bβ)
    (η Λ A M : ℝ) (hη0 : 0 ≤ η) (hΛ0 : 0 ≤ Λ) (hA0 : 0 ≤ A) (hM0 : 0 ≤ M)
    (hη : ∀ z ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}, ‖J₀ - Jc (u z)‖ ≤ η)
    (hΛ : ∀ z ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}, ‖fderiv ℝ Jc (u z)‖ ≤ Λ)
    (hA : ‖J₀‖ ≤ A)
    (hM : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p)
      (volume.restrict (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im})) ≤ ENNReal.ofReal M)
    (hs1 : CF * η ≤ 1 / 4) (hs2 : CF * Λ * (CK * r ^ (1 - 2 / p)) * M ≤ 1 / 4) :
    eLpNorm (fderiv ℝ (fderiv ℝ u)) (ENNReal.ofReal p)
        (volume.restrict (ball (x₀ : ℂ) (r / 2) ∩ {z : ℂ | 0 < z.im})) ≤
      ENNReal.ofReal (4 * (CF * (Bβ * (1 + A + η) * M)) *
        (1 + A + η + Λ * (CK * r ^ (1 - 2 / p)) * M)) := by
  sorry

end FiniteEnergyPlane
