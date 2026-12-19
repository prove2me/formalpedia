-- Prove2me | Theorems.hex_43.hex_07.Thm_PersuasionStopping_theorem_7
-- name    : PersuasionStopping.theorem_7
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:42.074073+00:00
-- url     : https://prove2.me/theorems/430777c3-7467-516f-9d43-3c963485b405
-- title:
--   Theorem 7 — saddle-point reformulation of the dual (corrected: the argmin clause assumes (OC-C) and complementary slackness)
-- statement:
--   Let $f\in\Delta_{\mu_0}$, $\Lambda^*\in B(T^\circ)$, $a^*\in\mathbb R^\Theta$ and a selection $\gamma$ of $\nabla U$ satisfy (FOC). Put $\beta^*_t=\gamma(t)=\nabla U(\hat\mu_t,t)$ and $b^*_0=a^*$, so $b^*_t=a^*+\int_{s<t}\beta^*_s\,d\Lambda^*(s)$. Then
--   (ii) for every $(\mu^*,\tau^*)\in\operatorname{supp}(f)$, $\Phi(\Lambda^*,b^*,\hat\mu,\mu^*,\tau^*)=\max_{\nu,\mu,\tau}\Phi(\Lambda^*,b^*,\nu,\mu,\tau)$, i.e. $(\hat\mu,\mu^*,\tau^*)$ is a maximizer; and
--   (i) if moreover $f$ satisfies (OC-C) and $L(f,\Lambda^*)=E_f[V]$, then $(\Lambda^*,b^*)$ minimizes $(\Lambda,b)\mapsto\max_{\nu,\mu,\tau}\Phi(\Lambda,b,\nu,\mu,\tau)$ over $\Lambda\in B(T^\circ)$, $b_0\in\mathbb R^\Theta$ and $\Lambda$-integrable $\beta$.
--
--   Differences from the source:
--   - correction: (Λ*, b*) ∈ argmin_{Λ,b} max Φ for any (Λ*, f, a*) satisfying (FOC) → the argmin clause under (FOC) together with (OC-C) and L(f,Λ*) = E_f[V]; the argmax clause under (FOC) alone; reason: the proof (p. 36) derives the argmin from "the complementary slackness condition" and the martingale property of the simple recommendation of f, which needs (OC-C); excluded cases: (FOC) triples without (OC-C) or complementary slackness, for the argmin clause only; without (OC-C) or without complementary slackness the printed argmin clause has counterexamples (DISPROOF.md)
--   - reading: Λ ∈ 𝕃 (blackboard L, never defined) → Λ ∈ B(T°); reason: the multiplier set of Lemma 1 and Theorem 1
--   - reading: β ∈ L¹(T); argmin over b → β Λ-integrable; the argmin ranges over (Λ, b_0, β); reason: b_t = b_0 + ∫_{s<t} β_s dΛ(s) needs Λ-integrability
--   - reading: max_{ν,μ,τ} and argmax → supremum in EReal over càdlàg Δ(Θ)-valued paths ν and (μ,τ) ∈ D; argmax = attains the supremum; reason: max may not be attained for an arbitrary (Λ, b)
--   - reading: compact time space T, "a continuous interval throughout the body" → T = [0, Tbar] with Tbar > 0; reason: the body's convention (Section 4 writes T = [0, T̄]); the continuum is kept, finite T is not used
--   - encoding: U and V indirect utilities (no measurability stated) → U and V Borel measurable (Model.Standing); reason: makes ∫ V df and ∫ U df Lebesgue integrals; excludes no case in which the paper's integrals are defined
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, Theorem 7, pp. 34-35

import Mathlib
import Definitions.hex_63.hex_48.Def_PersuasionStopping_Saddle

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

/-- **Theorem 7** (saddle-point reformulation; arXiv:2406.12278v4, Theorem 7, pp. 34-35).
Suppose `(Λ*, f, a*)` together with a selection `γ` of `∇U` satisfies (FOC). Let `β*_t = ∇U(μ̂_t, t)`
(`= γ t`) and `b*_0 = a*`, so `b*_t = a* + ∫_{s<t} β*_s dΛ*(s)`. Then
(ii) for all `(μ*, τ*) ∈ supp(f)`, `(μ̂, μ*, τ*) ∈ argmax_{ν, μ, τ} Φ(Λ*, b*, ν, μ, τ)`; and
(i) `(Λ*, b*) ∈ argmin_{Λ, b} max_{ν, μ, τ} Φ(Λ, b, ν, μ, τ)` — stated under (OC-C) and the
complementary slackness condition `L(f, Λ*) = E_f[V]`, which the paper's proof uses (p. 36). -/
theorem theorem_7 {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    (f : Measure ((Θ → ℝ) × ℝ)) (Λ : Measure ℝ) (a : Θ → ℝ) (γ : ℝ → Θ → ℝ)
    (hf : M.InDeltaMu0 f) (hΛ : M.IsMultiplier Λ) (hγ : M.IsSelection f Λ γ)
    (hfoc : M.FOC f Λ γ a) :
    (∀ p, InSupport f p →
      ((M.saddleFn Λ a γ (contBeliefN f) p.1 p.2 : ℝ) : EReal) = M.saddleSup Λ a γ) ∧
    (M.OCC f → M.ComplSlack f Λ →
      ∀ (Λ' : Measure ℝ) (b0 : Θ → ℝ) (β : ℝ → Θ → ℝ), M.SaddleDual Λ' β →
        M.saddleSup Λ a γ ≤ M.saddleSup Λ' b0 β) := by sorry

end PersuasionStopping
