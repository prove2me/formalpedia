-- Prove2me | Theorems.hex_0e.hex_f7.Thm_Nemytskii_exists_contDiffOn_lp_superposition_clm
-- name    : Nemytskii.exists_contDiffOn_lp_superposition_clm
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-17T22:11:42.85064+00:00
-- url     : https://prove2.me/theorems/0ef7d9ce-cd9d-5852-9654-b939dadc1f15
-- title:
--   C¹ superposition operators into L⁴ with operator-valued coefficient
-- statement:
--   Let $\mu$ be a measure on a separable metric space $\alpha$ (Borel $\sigma$-algebra) with $\mu(\alpha \setminus \Omega) = 0$ for an open set $\Omega$. Let $\Lambda, Y, E, E', F'$ be real normed spaces, $\iota : Y \to (\alpha \to E)$ linear with each $\iota y$ continuous on $\Omega$ and $\sup_\Omega\|\iota y\| \le C\|y\|$, let $\varepsilon > 0$ be such that $\|\iota y(z)\| < c$ for $z \in \Omega$ and $\|y\| < \varepsilon$, and let $\kappa : Y \to L^4(\mu; E')$ be continuous linear. Let $G : \Lambda \to \alpha \to E \to \mathcal L(E', F')$ be such that for $p \in B(p_0, r)$ the map $(z,a) \mapsto G(p,z,a)$ is continuous on $\Omega \times B(0,c)$, and for $z \in \Omega$ the map $(p,a) \mapsto G(p,z,a)$ is $C^2$ on $B(p_0,r) \times B(0,c)$ with derivatives of orders $0,1,2$ bounded by $K$. Then there is $T : \Lambda \times Y \to L^4(\mu; F')$, $C^1$ on $B(p_0,r) \times B(0,\varepsilon)$, with
--   $$T(p,y) = \big[z \mapsto G(p,z,\iota y(z))\,(\kappa y)(z)\big] \quad \mu\text{-a.e., for } (p,y) \in B(p_0,r)\times B(0,\varepsilon).$$
--
--   **Role.** Differentiability of superposition operators that are linear in an $L^4$ variable with a coefficient depending smoothly on a parameter and on a sup-controlled variable; together with the companion result normalized at zero it covers nonlinearities affine in the $L^4$ variable.
--
--   **Formalization Note.** The measure space is `α` with `[PseudoMetricSpace α] [SecondCountableTopology α] [BorelSpace α]`; $\iota$ is `Y →ₗ[ℝ] (α → E)`, $\kappa$ is `Y →L[ℝ] Lp E' 4 μ`; derivatives are `iteratedFDeriv ℝ k` of `fun w : Λ × E => G w.1 z w.2`.
-- source:
--   Superposition (Nemytskii) operators on Lebesgue spaces; cf. J. Appell, P. Zabrejko, Nonlinear Superposition Operators (CUP 1990); used in H. Hofer, K. Wysocki, E. Zehnder, Ann. IHP 13 (1996) (HWZ III)

import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

/-- **`C¹` superposition operators into `L⁴` with an operator-valued coefficient.** Let `μ` be a
measure on a separable metric space `α`, carried by an open set `Ω`. Let `ι` be a linear map from a
normed space `Y` to functions `α → E`, continuous on `Ω`, with `sup_Ω ‖ι y‖ ≤ C ‖y‖`, let
`ε > 0` be such that `‖ι y‖ < c` on `Ω` for `‖y‖ < ε`, and let `κ : Y → L⁴(μ; E')` be a
continuous linear map. Let `G : Λ → α → E → (E' →L[ℝ] F')` (normed `Λ`) be continuous in `(z, a)`
on `Ω × B(0, c)` and `C²` in `(p, a)` on `B(p₀, r) × B(0, c)`, with derivatives of orders
`0, 1, 2` bounded by `K` uniformly in `z ∈ Ω`. Then `(p, y) ↦ [z ↦ G p z (ι y z) (κ y z)]` is a
well-defined `C¹` map into `L⁴(μ; F')` on `B(p₀, r) × B(0, ε)`. -/
theorem exists_contDiffOn_lp_superposition_clm
    {α : Type} [PseudoMetricSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] [Fact (1 ≤ (4 : ℝ≥0∞))] (μ : Measure α) (Ω : Set α)
    (hΩ : IsOpen Ω) (hμ : μ Ωᶜ = 0)
    {Λ Y E E' F' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ι : Y →ₗ[ℝ] (α → E)) (C : ℝ) (hιc : ∀ y, ContinuousOn (ι y) Ω)
    (hιs : ∀ y, ∀ z ∈ Ω, ‖ι y z‖ ≤ C * ‖y‖) (κ : Y →L[ℝ] Lp E' 4 μ)
    (G : Λ → α → E → (E' →L[ℝ] F')) (p₀ : Λ) (r c K ε : ℝ) (hε : 0 < ε)
    (hεc : ∀ y ∈ ball (0 : Y) ε, ∀ z ∈ Ω, ‖ι y z‖ < c)
    (hcont : ∀ p ∈ ball p₀ r,
      ContinuousOn (fun w : α × E => G p w.1 w.2) (Ω ×ˢ ball (0 : E) c))
    (hsmooth : ∀ z ∈ Ω,
      ContDiffOn ℝ 2 (fun w : Λ × E => G w.1 z w.2) (ball p₀ r ×ˢ ball (0 : E) c))
    (hbd : ∀ k : ℕ, k ≤ 2 → ∀ z ∈ Ω, ∀ w ∈ ball p₀ r ×ˢ ball (0 : E) c,
      ‖iteratedFDeriv ℝ k (fun w : Λ × E => G w.1 z w.2) w‖ ≤ K) :
    ∃ T : Λ × Y → Lp F' 4 μ, ContDiffOn ℝ 1 T (ball p₀ r ×ˢ ball (0 : Y) ε) ∧
      ∀ w ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ᵐ z ∂μ, T w z = G w.1 z (ι w.2 z) (κ w.2 z) := by
  sorry

end Nemytskii
