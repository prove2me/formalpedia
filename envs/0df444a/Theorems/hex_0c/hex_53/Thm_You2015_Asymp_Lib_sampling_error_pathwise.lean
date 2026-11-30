-- Prove2me | Theorems.hex_0c.hex_53.Thm_You2015_Asymp_Lib_sampling_error_pathwise
-- name    : You2015.Asymp.Lib.sampling_error_pathwise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:42:17.508163+00:00
-- url     : https://prove2.me/theorems/0c533efc-70bd-51fd-8dae-d29776899f28
-- title:
--   Pathwise sampling-error bound (proof of Lemma 3.4, eq. (3.15))
-- statement:
--   Let $x$ be a solution of the sampled-data hybrid SDE
--   $$dx(t)=F(t)\,dt+g(x(t),r(t),t)\,dB(t),\qquad F(t)=f(x(t),r(t),t)+u(x(\delta_t),r(t),t),$$
--   with sampling period $\tau>0$ and sampling instants $\delta_t=\lfloor t/\tau\rfloor\tau$. Decompose $x(t)=x_0+\int_0^tF(s)\,ds+M(t)$, where $M$ is the continuous martingale part. For every sample path $\omega$ whose trajectory is continuous and whose drift is locally integrable, and every $t\ge0$,
--   $$|x(t)-x(\delta_t)|^2\le 2\tau\int_{\delta_t}^{t}|F(s)|^2\,ds+2\,|M(t)-M(\delta_t)|^2 .$$
--
--   This is the pathwise half of the proof of Lemma 3.4 (inequality (3.15)): the elementary bound $|a+b|^2\le2|a|^2+2|b|^2$ followed by the Cauchy–Schwarz inequality on an interval of length $t-\delta_t\le\tau$. Taking expectations and applying the Itô isometry to $M$ gives (3.15).
--
--   **Formalization Note** $M$ is `martC` and the admissible paths form `goodSet` in the definition file `You2015_Asymp_Lib_Base`; norms are extended nonnegative reals.
-- source:
--   S. You, W. Liu, J. Lu, X. Mao, Q. Qiu, Stabilization of hybrid systems by feedback control based on discrete-time state observations, SIAM J. Control Optim. 53(2) (2015) 905-925; also S. You, PhD thesis, Univ. of Strathclyde, 2015, Ch. 4, Lemma 3.4, proof of inequality (3.15)

import Mathlib
import Definitions.hex_3b.hex_bb.Def_You2015_Asymp_Lib_Base

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open You2015.Shared You2015.Asymp

namespace You2015.Asymp.Lib
theorem sampling_error_pathwise {Ω : Type*} [MeasurableSpace Ω] {n m N : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : HybridSetup P m N Γ r₀}
    {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ≥0} (hτ : 0 < τ) {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ω : Ω} (hω : ω ∈ goodSet S f u τ x) (t : ℝ≥0) :
    ‖x t ω - x (delta τ t) ω‖ₑ ^ 2 ≤
      2 * ((τ : ℝ≥0∞) * ∫⁻ s in Set.Icc (delta τ t : ℝ) t, ‖drift S f u τ x s.toNNReal ω‖ₑ ^ 2)
      + 2 * ‖martC S f u τ x₀ x t ω - martC S f u τ x₀ x (delta τ t) ω‖ₑ ^ 2 := by sorry
end You2015.Asymp.Lib
