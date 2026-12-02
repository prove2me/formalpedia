-- Prove2me | Theorems.hex_32.hex_d5.Thm_GPhNGIDiffusion_EMError_transition_minorization
-- name    : GPhNGIDiffusion.EMError.transition_minorization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:35:11.540162+00:00
-- url     : https://prove2.me/theorems/32d5f008-5d82-5247-b29e-e0578f94e6c5
-- title:
--   Small-time minorization: bounded sets are small for the diffusion
-- statement:
--   Small-time Doeblin minorization for an additive-noise diffusion with nondegenerate noise.
--
--   Let $b:\mathbb R^d\to\mathbb R^d$ be globally Lipschitz, let $\sigma$ be an invertible $d\times d$ matrix, and let $P_t(x,\cdot)$ be the transition function of
--   $$dX_t=b(X_t)\,dt+\sigma\,dB_t .$$
--   Then there is a time $T>0$, depending only on $b$ and $\sigma$, with the following property. For every $R$ there are a constant $\alpha>0$ and a probability measure $\nu$ such that
--   $$P_T(x,A)\ \ge\ \alpha\,\nu(A)\qquad\text{for all Borel }A\text{ and all }x\text{ with }|x|\le R .$$
--
--   In the language of Meyn–Tweedie, every bounded set is small for the time-$T$ skeleton. Combined with a Lyapunov drift condition, this is the minorization hypothesis of Harris' theorem, used to prove the exponential ergodicity of Lemma A.1 of the mission source.
--
--   **Formalization Note.** $P$ is the mission predicate `IsTransitionFunction b σ P`. Invertibility of $\sigma$ is stated as `IsUnit σ.det`; for the model of the mission it follows from the ellipticity of $\sigma\sigma'$.
-- source:
--   Mission source, Appendix A, proof of Lemma A.1 (exponential ergodicity via Lyapunov function and minorization; cf. Meyn–Tweedie, Stability of Markovian processes III, and Hairer–Mattingly 2011, Assumption 2). Bounded sets are small: standard for nondegenerate additive-noise diffusions.

import Mathlib
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.EMError

theorem transition_minorization {d : ℕ}
    (b : EthierKurtz.SDEState d → EthierKurtz.SDEState d) (K : ℝ≥0) (hb : LipschitzWith K b)
    (σ : Matrix (Fin d) (Fin d) ℝ) (hσ : IsUnit σ.det)
    (P : ℝ≥0 → EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d))
    (hP : IsTransitionFunction b σ P) :
    ∃ T : ℝ≥0, 0 < T ∧ ∀ R : ℝ, ∃ α : ℝ, 0 < α ∧ ∃ ν : Measure (EthierKurtz.SDEState d),
      IsProbabilityMeasure ν ∧ ∀ x, ‖x‖ ≤ R → ∀ A, MeasurableSet A →
        ENNReal.ofReal α * ν A ≤ P T x A := by sorry

end GPhNGIDiffusion.EMError
