-- Prove2me | Theorems.hex_3e.hex_cb.Thm_FiniteEnergyPlane_exists_eLpNorm_diffQuot_partials_halfBall_le_of_add_eq_zero
-- name    : FiniteEnergyPlane.exists_eLpNorm_diffQuot_partials_halfBall_le_of_add_eq_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T17:42:09.567895+00:00
-- url     : https://prove2.me/theorems/3ecb56d9-f251-5043-b378-66662ad4ade6
-- title:
--   Uniform tangential difference-quotient bound on an upper half-ball for solutions of the nonlinear Cauchy-Riemann equation with totally real boundary values, under explicit structural constants, p > 2
-- statement:
--   Let $p>2$, let $E$ be a finite-dimensional real vector space, $J:E\to\operatorname{End}_{\mathbb R}(E)$ any map, and $L\subseteq E$ a linear subspace. Write $H=\{\operatorname{Im}z>0\}$. Let $x_0\in\mathbb R$, $0<r$, $3r\le R_0$, and
--   $$B^+=B(x_0,R_0)\cap\{\operatorname{Im}z\ge0\},\qquad V=B(x_0,R_0)\cap H.$$
--   Let $u:\mathbb C\to E$ be continuous on $B^+$, of class $C^1$ on $V$, with $\partial_su+J(u)\partial_tu=0$ on $V$, $u(x)\in L$ for real $x\in B(x_0,R_0)$, and $Du\in L^p(V)$. Let $J_0\in\operatorname{End}_{\mathbb R}(E)$ and constants $C_f,C_M,\Lambda,\varepsilon,A$ with $\Lambda,\varepsilon\ge0$ satisfy:
--
--   1. $\|\xi_s\|_{L^p(H)}+\|\xi_t\|_{L^p(H)}\le C_f\,\|\xi_s+J_0\xi_t\|_{L^p(H)}$ for every compactly supported $\xi:\mathbb C\to E$ that is continuous on $\{\operatorname{Im}z\ge0\}$, $C^1$ on $H$, with $\xi(x)\in L$ for real $x$ and $\xi_s,\xi_t\in L^p(H)$;
--   2. $\|\xi(z)\|\le C_M\big(\|\xi_s\|_{L^p(H)}+\|\xi_t\|_{L^p(H)}\big)$ for every $z$ with $\operatorname{Im}z\ge0$ and every $\xi$ continuous on $\{\operatorname{Im}z\ge0\}$, $C^1$ on $H$, with $\operatorname{tsupport}\xi\subseteq B(x_0,2r)$ and $\xi_s,\xi_t\in L^p(H)$;
--   3. $\|J(u(z))-J_0\|\le\varepsilon$ and $\|J(u(z))-J(u(z'))\|\le\Lambda\|u(z)-u(z')\|$ for $z,z'\in B^+$;
--   4. $\|\partial_tu\|_{L^p(V)}\le A$, $C_f\varepsilon\le\tfrac14$ and $C_f\Lambda C_MA\le\tfrac14$.
--
--   Then there is $C$ such that for every real $h$ with $0<|h|<r$
--   $$\Big\|\frac{\partial_su(\cdot+h)-\partial_su}{h}\Big\|_{L^p(B(x_0,r)\cap H)}+\Big\|\frac{\partial_tu(\cdot+h)-\partial_tu}{h}\Big\|_{L^p(B(x_0,r)\cap H)}\le C.$$
--
--   Role: the boundary (half-ball) counterpart of `JHolomorphic.eLpNorm_diffQuot_partials_le_of_add_eq_zero`, stated with the structural constants as hypotheses so that it applies to any totally real boundary condition once a half-plane $L^p$ estimate and a half-plane sup bound are available.
--
--   **Formalization Note** Partials are `fderiv ℝ u z 1` and `fderiv ℝ u z Complex.I`; the shift is `z + h` with `h : ℝ` coerced to `ℂ`, and the quotient is `h⁻¹ • (…)`. Norms are `eLpNorm … (ENNReal.ofReal p)` for Lebesgue measure restricted to the indicated set; constants enter as `ENNReal.ofReal _`. $Du\in L^p(V)$ is `MemLp (fderiv ℝ u) …`; hypothesis 2 uses the extended norm `‖ξ z‖ₑ`. $C$ does not depend on $h$.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, §4 (boundary regularity); D. McDuff and D. Salamon, J-holomorphic Curves and Symplectic Topology, Appendix B.4

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff

/-- Uniform tangential difference-quotient bound on an upper half-ball under explicit constants,
`p > 2`. Write `H = {Im z > 0}`, `B⁺ = B(x₀, R₀) ∩ {Im z ≥ 0}` and `V = B(x₀, R₀) ∩ H` for a real
`x₀`, and let `0 < r` with `3 r ≤ R₀`. Let `u : ℂ → E` be continuous on `B⁺`, of class `C¹` on `V`,
with `∂ₛu + J(u) ∂ₜu = 0` on `V`, `u(x) ∈ L` for real `x ∈ B(x₀, R₀)`, and `Du ∈ L^p(V)`.
Assume, for a fixed linear map `J₀` and constants `Cf, CM, Λ, ε, A`:
* `‖ξₛ‖_{L^p(H)} + ‖ξₜ‖_{L^p(H)} ≤ Cf ‖ξₛ + J₀ ξₜ‖_{L^p(H)}` for every compactly supported `ξ`,
  continuous on `{Im z ≥ 0}`, `C¹` on `H`, with `ξ(x) ∈ L` for real `x` and partials in `L^p(H)`;
* `‖ξ(z)‖ ≤ CM (‖ξₛ‖_{L^p(H)} + ‖ξₜ‖_{L^p(H)})` for `Im z ≥ 0` and every `ξ` continuous on
  `{Im z ≥ 0}`, `C¹` on `H`, with `tsupport ξ ⊆ B(x₀, 2 r)` and partials in `L^p(H)`;
* `‖J(u z) - J₀‖ ≤ ε` and `‖J(u z) - J(u z')‖ ≤ Λ ‖u z - u z'‖` on `B⁺`, with `0 ≤ ε`, `0 ≤ Λ`;
* `‖∂ₜu‖_{L^p(V)} ≤ A`, `Cf ε ≤ 1/4` and `Cf Λ CM A ≤ 1/4`.
Then there is `C` such that for every real `h` with `0 < |h| < r` the difference quotients
`h⁻¹ (∂ₛu(z + h) - ∂ₛu(z))` and `h⁻¹ (∂ₜu(z + h) - ∂ₜu(z))` have `L^p(B(x₀, r) ∩ H)` norms
summing to at most `C`. -/
theorem exists_eLpNorm_diffQuot_partials_halfBall_le_of_add_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p)
    (J : E → E →L[ℝ] E) (L : Submodule ℝ E) (x₀ R₀ r : ℝ) (hr : 0 < r) (h3r : 3 * r ≤ R₀)
    (u : ℂ → E) (hc : ContinuousOn u (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im}))
    (hs : ContDiffOn ℝ 1 u (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im}))
    (hhol : ∀ z ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im},
      fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z Complex.I) = 0)
    (hbdry : ∀ x : ℝ, (x : ℂ) ∈ ball (x₀ : ℂ) R₀ → u x ∈ L)
    (hLp : MemLp (fderiv ℝ u) (ENNReal.ofReal p)
      (volume.restrict (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im})))
    (J₀ : E →L[ℝ] E) (Cf CM Λ ε A : ℝ) (hΛ : 0 ≤ Λ) (hε : 0 ≤ ε)
    (hCf : ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal Cf * eLpNorm (fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}))
    (hCM : ∀ ξ : ℂ → E, ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → tsupport ξ ⊆ ball (x₀ : ℂ) (2 * r) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      ∀ z : ℂ, 0 ≤ z.im → ‖ξ z‖ₑ ≤ ENNReal.ofReal CM *
        (eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im})))
    (hJε : ∀ z ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im}, ‖J (u z) - J₀‖ ≤ ε)
    (hJΛ : ∀ z ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im},
      ∀ z' ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im}, ‖J (u z) - J (u z')‖ ≤ Λ * ‖u z - u z'‖)
    (hA : eLpNorm (fun z => fderiv ℝ u z Complex.I) (ENNReal.ofReal p)
      (volume.restrict (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im})) ≤ ENNReal.ofReal A)
    (hsm1 : Cf * ε ≤ 1 / 4) (hsm2 : Cf * Λ * CM * A ≤ 1 / 4) :
    ∃ C : ℝ, ∀ h : ℝ, h ≠ 0 → |h| < r →
      eLpNorm (fun z => h⁻¹ • (fderiv ℝ u (z + h) 1 - fderiv ℝ u z 1)) (ENNReal.ofReal p)
          (volume.restrict (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im})) +
        eLpNorm (fun z => h⁻¹ • (fderiv ℝ u (z + h) Complex.I - fderiv ℝ u z Complex.I))
          (ENNReal.ofReal p) (volume.restrict (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im})) ≤
        ENNReal.ofReal C := by
  sorry

end FiniteEnergyPlane
