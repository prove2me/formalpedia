-- Prove2me | Theorems.hex_14.hex_13.Thm_DynPrincipalAgent_HJB_example_7_6_paths
-- name    : DynPrincipalAgent.HJB.example_7_6_paths
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:06:20.416599+00:00
-- url     : https://prove2.me/theorems/1413cf61-c720-59aa-b3d3-6a61c6ae2600
-- title:
--   Example 7.6: explicit contracts inducing a profitable quit
-- statement:
--   This records the explicit computations in Example 7.6, in which the principal prefers to induce the agent to quit. Fix $C_0>0$ and $n\ge1$, set $T=1$, $f(\eta)=-e^{-\eta}$, $c^{\theta}\equiv e^{-C_0}$ and $x_0=-2e^{-C_0}$, and let
--   $$R^{\theta_0}_t=\big[x_0+3e^{-C_0}t\big]\mathbf 1_{[0,\frac12)}(t)-e^{-C_0}(1-t)\mathbf 1_{[\frac12,1]}(t),\qquad R^{\theta_1}_t=\big[x_0-nt\big]\mathbf 1_{[0,\frac12)}(t)+2\big(x_0-\tfrac n2\big)(1-t)\mathbf 1_{[\frac12,1]}(t),$$
--   $$\overline L_t=\int_t^1f(C_0)\,ds,\qquad \eta_t=C_0\mathbf 1_{[0,\frac12)}(t)+(C_0-\ln3)\mathbf 1_{[\frac12,1]}(t),\qquad \tilde\eta\equiv-\ln(n+4e^{-C_0}).$$
--   Let $X_s=x_0-\int_0^sf(\eta_r)\,dr$ be the forward process of the contract $(\eta,0)$ for agent $\theta_0$ started at $(0,x_0)$. Then:
--   1. $R^{\theta_1}_t\le R^{\theta_0}_t\le\overline L_t=-e^{-C_0}(1-t)$ for $t\in[0,1]$;
--   2. $X_s>\underline L^{\theta_0}_s=R^{\theta_0}_s-e^{-C_0}$ for $s\in[0,\tfrac12)$, and $X_{1/2}=\underline L^{\theta_0}_{1/2}$, so the agent quits at $\tau=\tfrac12$;
--   3. $X_1=0$;
--   4. the contract $(\tilde\eta,0)$ for agent $\theta_1$ started at $(\tfrac12,x_0-\tfrac n2)=(\tfrac12,R^{\theta_1}_{1/2})$ also ends at $0$:
--   $$x_0-\tfrac n2-\int_{1/2}^1f(\tilde\eta)\,dr=0;$$
--   5. its value to the principal (with $Z=0$, so $I^h=0$) is
--   $$\int_{1/2}^1(0-\tilde\eta)\,dr=\tfrac12\ln(n+4e^{-C_0}).$$
--
--   These identities give $u_1(\theta_0;0,x_0)\ge\tfrac12\ln(n+4e^{-C_0})-\tfrac12C_0\to\infty$ as $n\to\infty$. This is the mechanism by which the principal benefits from the agent's quitting (7.9).
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Example 7.6 and its proof, pp. 36–37.

import Mathlib

open MeasureTheory Set Real

namespace DynPrincipalAgent.HJB
theorem example_7_6_paths (C₀ : ℝ) (hC : 0 < C₀) (n : ℝ) (hn : 1 ≤ n) :
    let x0 := -2 * exp (-C₀)
    let η : ℝ → ℝ := fun t => if t < 1 / 2 then C₀ else C₀ - log 3
    let X : ℝ → ℝ := fun s => x0 - ∫ r in (0:ℝ)..s, -exp (-(η r))
    let R0 : ℝ → ℝ := fun t => if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t)
    let R1 : ℝ → ℝ := fun t => if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t)
    let Lbar : ℝ → ℝ := fun t => ∫ _r in t..(1:ℝ), -exp (-C₀)
    let ηt : ℝ := -log (n + 4 * exp (-C₀))
    (∀ t ∈ Icc (0:ℝ) 1, R1 t ≤ R0 t ∧ R0 t ≤ Lbar t ∧ Lbar t = -exp (-C₀) * (1 - t)) ∧
    (∀ s ∈ Ico (0:ℝ) (1 / 2), R0 s - exp (-C₀) < X s) ∧
    X (1 / 2) = R0 (1 / 2) - exp (-C₀) ∧ X 1 = 0 ∧
    (x0 - n / 2) - (∫ _r in (1 / 2 : ℝ)..1, -exp (-ηt)) = 0 ∧
    ∫ _r in (1 / 2 : ℝ)..1, (0 - ηt) = (1 / 2) * log (n + 4 * exp (-C₀)) := by sorry
end DynPrincipalAgent.HJB
