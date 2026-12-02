-- Prove2me | Theorems.hex_0c.hex_46.Thm_DynPrincipalAgent_HJB_example_7_6_closed_forms
-- name    : DynPrincipalAgent.HJB.example_7_6_closed_forms
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:49:11.498336+00:00
-- url     : https://prove2.me/theorems/0c46692a-0faa-5423-9898-18dccd811e9a
-- title:
--   Example 7.6: $I^h=\theta z$, $H=\theta z^2/2$, $I^f(y)=-\ln(-y)$
-- statement:
--   In the model of Example 7.6, with $f(\theta;t,\eta)=-e^{-\eta}$ and $h(\theta;t,\alpha)=\frac{\alpha^2}{2\theta}$ for types $\theta\in\{\theta_0,\theta_1\}\subset(0,\infty)$, the functions of (2.10)–(2.11) are explicit. For every type $\theta$, time $t$ and $z\in\mathbb R$,
--   $$I^h(\theta;t,z)=\theta z,\qquad H(\theta;t,z)=\frac{\theta z^2}{2},$$
--   and for every $y\le f(\theta;t,C_0)=-e^{-C_0}$,
--   $$I^f(\theta;t,y)=-\ln(-y).$$
--
--   These are the formulas used in the proof of Example 7.6. The agent's optimal effort under sensitivity $Z$ is $\theta Z$, so the principal's running reward is $\theta_0Z_s-\eta_s$. The constant payment $\tilde\eta=-\ln(n+4e^{-C_0})$ is $I^f$ evaluated at the utility level $-(n+4e^{-C_0})$.
--
--   **Formalization Note** The type space is `Bool` (`false` $=\theta_0$, `true` $=\theta_1$). The statement holds for arbitrary values of the remaining model data ($\Lambda_0$, $\Lambda_1$, $\rho$, $R$, $c$, $c^P$), which do not enter $I^h$, $H$ or $I^f$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Example 7.6, pp. 36-37 (f(θ; t, η) = −e^{−η}, h(θ; t, α) = α²/(2θ); the proof uses the effort θ0 Z_s and η̃ = −ln(n + 4e^{−C0})), with (2.10)-(2.11), p. 8.

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology Real
open scoped NNReal

namespace DynPrincipalAgent.HJB
theorem example_7_6_closed_forms (C₀ Λ₀ Λ₁ : ℝ) (ρ : ℝ → ℝ) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    (R c : Bool → ℝ → ℝ) (cP : ℝ → ℝ) :
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let M : Model Bool :=
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := ρ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := c, cP := cP }
    ∀ (b : Bool) (t : ℝ),
      (∀ z : ℝ, M.Ih b t z = th b * z) ∧
      (∀ z : ℝ, M.H b t z = th b * z ^ 2 / 2) ∧
      (∀ y : ℝ, y ≤ -exp (-C₀) → M.If b t y = -log (-y)) := by sorry
end DynPrincipalAgent.HJB
