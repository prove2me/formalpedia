-- Prove2me | Theorems.hex_27.hex_3e.Thm_DynPrincipalAgent_HJB_eq_2_20_cauchy_schwarz
-- name    : DynPrincipalAgent.HJB.eq_2_20_cauchy_schwarz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:00:48.290787+00:00
-- url     : https://prove2.me/theorems/273ebb2e-b63a-569f-a798-a1bca1b27ddb
-- title:
--   Cauchy–Schwarz form of (2.20): $\mathbb E^{\theta,Z}\int_t^T|Z|\le C\sqrt{(T-t)(\overline L^\theta_t-x)}$
-- statement:
--   Let Assumption 2.2 hold. There is a constant $C>0$ depending only on $T$, $C_0$, $\Lambda_0$ such that the following holds. For every type $\theta$, every $0\le t<T$, every $x\le\overline L^\theta_t$ and every $(\eta,Z)\in\mathcal A^\theta_{t,x}$, with Girsanov measure $\mathbb P^{\theta,Z}$,
--   $$
--   \mathbb E^{\theta,Z}\Big[\int_t^T|Z_s|\,ds\Big]\le C\sqrt{(T-t)\,(\overline L^\theta_t-x)}
--   \qquad\text{and}\qquad
--   \mathbb E^{\theta,Z}\Big[\int_t^T(C_0-\eta_s)\,ds\Big]\le C\,(\overline L^\theta_t-x).
--   $$
--
--   This is the form in which the a priori estimate (2.20) of Lemma 2.5 is used repeatedly in the paper. Examples are the proof of Lemma 3.6, Case 1 and Case 2 of the proof of Proposition 2.8, and Step 2 of the proof of Proposition 6.1 (ii). There the principal's running reward is bounded by $\mathbb E^{\theta,Z}\int_t^T(C|Z_s|+C_0-\eta_s)\,ds\le C\big[\sqrt{(T-t)(\overline L^\theta_t-x)}+(\overline L^\theta_t-x)\big]$. The square root comes from the Cauchy–Schwarz inequality $\mathbb E\int|Z|\le\sqrt{T-t}\,\big(\mathbb E\int|Z|^2\big)^{1/2}$.
--
--   **Formalization Note** Expectations are lower integrals of `ENNReal.ofReal` of the integrands, so no integrability is assumed. The constant has the form `∀ T C₀ Λ₀, ∃ C`, uniform over models with these constants.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Lemma 2.5 (2.20), p. 10, as used in the proof of Lemma 3.6 (p. 42: "E^{θ,Z}[∫_t^T (C|Z_s| + |η_s|) ds] ≤ C√(T−t)(E^{θ,Z}[∫_t^T (|Z_s|² + |η_s|²) ds])^{1/2} ≤ C√(T−t)(L̄_t − R_t + T − t − R_t)^{1/2}") and in the proofs of Proposition 2.8 (p. 40) and Proposition 6.1 (ii), Step 2 (p. 46: "≤ C E[√((T−τ)(L̄−X)) + (L̄−X)]").

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem eq_2_20_cauchy_schwarz : ∀ (T : ℝ≥0) (C₀ Λ₀ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ),
      t < M.T → x ≤ M.Lbar θ t →
      ∀ η Z : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z →
      ∀ I : ℝ≥0 → Ω → ℝ,
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I →
        (∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal |Z r.toNNReal ω|
            ∂volume ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
          ≤ ENNReal.ofReal (C * Real.sqrt (((M.T : ℝ) - t) * (M.Lbar θ t - x)))) ∧
        (∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal (M.C₀ - η r.toNNReal ω)
            ∂volume ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
          ≤ ENNReal.ofReal (C * (M.Lbar θ t - x))) := by sorry
end DynPrincipalAgent.HJB
