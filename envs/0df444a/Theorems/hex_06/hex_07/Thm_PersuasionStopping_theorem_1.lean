-- Prove2me | Theorems.hex_06.hex_07.Thm_PersuasionStopping_theorem_1
-- name    : PersuasionStopping.theorem_1
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:59.97974+00:00
-- url     : https://prove2.me/theorems/06073d26-a4b2-54dd-a44e-449f7d893870
-- title:
--   Theorem 1 — first-order characterization of the relaxed problem (R): sufficiency and, under Assumptions 1-2, necessity
-- statement:
--   **Sufficiency.** Let $f\in\Delta_{\mu_0}$. If there exist $\Lambda\in B(T^\circ)$, $a\in\mathbb R^\Theta$ and a selection $\gamma$ of subgradients such that $l_{f,\Lambda}(\mu,t)\le a\cdot\mu$ on $\Delta(\Theta)\times T$ with equality at every point of the support of $f$ (FOC), $f$ satisfies (OC-C), and $L(f,\Lambda)=E_f[V]$, then $f$ solves (R).
--
--   **Necessity.** Under Assumptions 1 and 2, for every solution $f$ of (R) there exist $\Lambda$ solving (D) (a minimizer of $\Lambda\mapsto\sup_{f}L(f,\Lambda)$ over $B(T^\circ)$), $a\in\mathbb R^\Theta$ and a selection of subgradients such that (FOC) holds.
--
--   Differences from the source:
--   - reading: B(T°) = positive Borel measures on T° → finite positive Borel measures on ℝ with no mass outside [0, Tbar); reason: Λ(t) = Λ([0,t)) is used as a real cumulative function throughout (pp. 7, 37, 47)
--   - encoding: ∇_μU(μ̂_τ, τ), "any selection of subgradients" at the continuation belief → γ(τ) a subgradient of the degree-1 homogeneous extension of U(·,τ) on ℝ^Θ_{≥0} at ∫_{y>τ} μ df, for every τ ∈ T°; reason: by homogeneity the subgradients at f(τ′>τ)·μ̂_τ and at μ̂_τ coincide when f(τ′>τ) > 0; when nothing continues the point is 0, as in the necessity proof (p. 33)
--   - reading: a selection of subgradients → γ depends on τ only and is Λ-integrable; reason: l_{f,Λ} integrates ∇U(μ̂_τ,τ) dΛ(τ) (p. 7), which needs a function of τ with an integral
--   - reading: equality on the support of f → equality at every point of the topological support of f; reason: the support of a measure is its topological support
--   - encoding: complementary slackness L(f,Λ) = E_f[V] → G(f) is Λ-integrable and L(f,Λ) = ∫ V df; reason: keeps ∫ G(f) dΛ from taking Lean's default value 0
--   - encoding: Λ solving (D) → DualOptD Λ: Λ ∈ B(T°) and sup_f L(f,Λ) = inf_Λ′ sup_f L(f,Λ′) in EReal; reason: the dual half of "f, Λ solve (D)"; f itself solves (R)
--   - reading: compact time space T, "a continuous interval throughout the body" → T = [0, Tbar] with Tbar > 0; reason: the body's convention (Section 4 writes T = [0, T̄]); the continuum is kept, finite T is not used
--   - encoding: U and V indirect utilities (no measurability stated) → U and V Borel measurable (Model.Standing); reason: makes ∫ V df and ∫ U df Lebesgue integrals; excludes no case in which the paper's integrals are defined
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, Theorem 1, pp. 7-8

import Mathlib
import Definitions.hex_06.hex_78.Def_PersuasionStopping_Model

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

/-- **Theorem 1** (First-order characterization; Koh, Sanguanmoo & Zhong, *Persuasion and Optimal
Stopping*, arXiv:2406.12278v4, Theorem 1, pp. 7-8).

*Sufficiency.* A joint distribution `f ∈ Δ_{μ0}` solves (R) if there exist `Λ ∈ B(T°)`, `a ∈ ℝ^Θ`
and a selection of subgradients `γ` such that `l_{f,Λ}(μ, t) ≤ a · μ` with equality on the support
of `f` (FOC), `f` satisfies (OC-C), and `L(f, Λ) = E_f[V]`.

*Necessity.* Under Assumptions 1 and 2, for every solution `f` of (R) there exist `Λ` solving (D)
(a minimizer of `Λ ↦ sup_f L(f, Λ)`), `a ∈ ℝ^Θ` and a selection of subgradients with (FOC). -/
theorem theorem_1 {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ) (hM : M.Standing) :
    (∀ (f : Measure ((Θ → ℝ) × ℝ)) (Λ : Measure ℝ) (a : Θ → ℝ) (γ : ℝ → Θ → ℝ),
      M.InDeltaMu0 f → M.IsMultiplier Λ → M.IsSelection f Λ γ → M.FOC f Λ γ a → M.OCC f →
        M.ComplSlack f Λ → M.SolvesR f) ∧
    (M.Assumption1 → M.Assumption2 → ∀ f : Measure ((Θ → ℝ) × ℝ), M.SolvesR f →
      ∃ Λ : Measure ℝ, M.DualOptD Λ ∧
        ∃ (a : Θ → ℝ) (γ : ℝ → Θ → ℝ), M.IsSelection f Λ γ ∧ M.FOC f Λ γ a) := by sorry

end PersuasionStopping
