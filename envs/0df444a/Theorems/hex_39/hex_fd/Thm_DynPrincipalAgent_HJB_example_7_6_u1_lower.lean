-- Prove2me | Theorems.hex_39.hex_fd.Thm_DynPrincipalAgent_HJB_example_7_6_u1_lower
-- name    : DynPrincipalAgent.HJB.example_7_6_u1_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:07:03.666598+00:00
-- url     : https://prove2.me/theorems/39fdfd52-76c3-5fd1-b505-0d6cd4703ddc
-- title:
--   Example 7.6: $u_1(\theta_0;0,x_0)\ge\frac12\ln(n+4e^{-C_0})-\frac12C_0$
-- statement:
--   Consider the model of Example 7.6: horizon $T=1$, types $\theta_0,\theta_1>0$, $f(\theta;t,\eta)=-e^{-\eta}$, $h(\theta;t,\alpha)=\frac{\alpha^2}{2\theta}$, $c^\theta\equiv e^{-C_0}$, $c^P\equiv0$, $x_0=-2e^{-C_0}$, $n\ge1$, and the reservations $R^{\theta_0},R^{\theta_1}$ of the example. There are constants $\Lambda_0,\Lambda_1$ and a linear modulus $\rho(\delta)=K\delta$ for which the model satisfies Assumptions 2.2 and 3.1, and, on any probability space carrying a Brownian motion,
--   $$u_1(\theta_0;0,x_0)\ge\tfrac12\ln\big(n+4e^{-C_0}\big)-\tfrac12C_0 .$$
--   Here $u_1$ is the principal's value (3.9) with at most one quitting. In particular, $u_1(\theta_0;0,x_0)\to\infty$ as $n\to\infty$.
--
--   This is the conclusion of Example 7.6. The principal offers $\theta_0$ the contract $\eta=C_0\mathbf 1_{[0,\frac12)}+(C_0-\ln3)\mathbf 1_{[\frac12,1]}$, $Z=0$, which makes him quit at $\tau=\frac12$. She then hires the agent $\theta_1$, whose value to her is at least $\frac12\ln(n+4e^{-C_0})$:
--   $$u_1(\theta_0;0,x_0)\ge J_1(\theta_0;0,x_0,\eta,0)=\int_0^{1/2}\big[\theta_0\cdot0-\eta_s\big]ds+\bar u_0\big(\tfrac12\big)\ge-\tfrac12C_0+V^P_0\big(\theta_1;\tfrac12\big)\ge\tfrac12\ln\big(n+4e^{-C_0}\big)-\tfrac12C_0 .$$
--   For large $n$ this exceeds the value of the standard (committed) contract, so the principal prefers to induce the first agent to quit and hire the cheaper one. This is (7.9).
--
--   **Formalization Note** The type space is `Bool` (`false` $=\theta_0$, `true` $=\theta_1$). $u_1$ is `Model.u1`, the supremum of the recorded values `valSetWith` with new-hire value $\bar u_0$ (`Model.u0bar`). The lower bound uses that this set is bounded above, which follows from the standing assumptions.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Example 7.6, pp. 36-37 ("Then, lim_{n→∞} u1(θ0; 0, x0) = ∞"; proof: u1(θ0; 0, x0) ≥ J1(θ0; 0, x0, η, Z) ≥ −½C0 + u0(θ1; ½, x0 − n/2) ≥ ½ ln(n + 4e^{−C0}) − ½C0); u1 from (3.9), ū0 from (3.7).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem example_7_6_u1_lower (C₀ : ℝ) (hC : 0 < C₀) (n : ℝ) (hn : 1 ≤ n) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀)
    (h1 : 0 < θ₁) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) :
    let x0 := -2 * exp (-C₀)
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let R : Bool → ℝ → ℝ := fun b t =>
      if b then (if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t))
      else (if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t))
    let Mk : ℝ → ℝ → ℝ → Model Bool := fun Λ₀ Λ₁ K =>
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := fun δ => K * δ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := fun _ _ => exp (-C₀), cP := fun _ => 0 }
    ∃ Λ₀ Λ₁ K : ℝ, (Mk Λ₀ Λ₁ K).Standing ∧
      (1 / 2) * log (n + 4 * exp (-C₀)) - C₀ / 2 ≤ (Mk Λ₀ Λ₁ K).u1 S false 0 x0 := by sorry
end DynPrincipalAgent.HJB
