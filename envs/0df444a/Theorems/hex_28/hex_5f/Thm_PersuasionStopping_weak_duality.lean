-- Prove2me | Theorems.hex_28.hex_5f.Thm_PersuasionStopping_weak_duality
-- name    : PersuasionStopping.weak_duality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:03:03.25147+00:00
-- url     : https://prove2.me/theorems/285fc3c5-ca48-5984-bff5-5e2b378064ae
-- title:
--   Weak duality for the Lagrangian problem (D)
-- statement:
--   In the finite-state persuasion model, let $f\in\Delta_{\mu_0}$ satisfy the conditional obedience constraint (OC-C): the slack $G(f)(t)\ge 0$ for every $t\in[0,\bar T)$. Let $\Lambda$ be a finite positive Borel measure on $[0,\bar T)$. Then
--   $$\int V\,df\ \le\ \sup_{f'\in\Delta_{\mu_0}} L(f',\Lambda),\qquad L(f',\Lambda)=\int V\,df'+\int G(f')\,d\Lambda .$$
--
--   Consequently the value of (R) is bounded by the dual value $\inf_\Lambda\sup_{f'}L(f',\Lambda)$. This is the inequality used to certify optimal pairs $(f,\Lambda)$ for (D).
--
--   **Formalization Note.** The dual function $\sup_{f'}L(f',\Lambda)$ is taken in the extended reals.
-- source:
--   Koh, Sanguanmoo & Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, https://arxiv.org/abs/2406.12278v4, §2.2, the Lagrangian problem (D), p. 7

import Mathlib
import Definitions.hex_06.hex_78.Def_PersuasionStopping_Model

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PersuasionStopping

/-- Weak duality for (D): every feasible `f` and every multiplier `Λ` satisfy
`E_f[V] ≤ sup_{f'} L(f', Λ)`. -/
theorem weak_duality {Θ : Type} [Fintype Θ] (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ))
    (Λ : Measure ℝ) (hf : M.FeasibleR f) (hΛ : M.IsMultiplier Λ) :
    ((∫ p, M.V p.1 p.2 ∂f : ℝ) : EReal) ≤ M.outerSup Λ := by sorry

end PersuasionStopping
