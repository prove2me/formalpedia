-- Prove2me | Theorems.hex_2e.hex_03.Thm_You2015_Asymp_Lib_sampling_martingale_isometry
-- name    : You2015.Asymp.Lib.sampling_martingale_isometry
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:42:19.515734+00:00
-- url     : https://prove2.me/theorems/2e03cd29-4683-5698-9ecf-2f1a53db0929
-- title:
--   Itô isometry for the martingale part of the hybrid SDE solution
-- statement:
--   Let $x$ solve the sampled-data hybrid SDE
--   $$x(t)=x_0+\int_0^t\big(f(x(s),r(s),s)+u(x(\delta_s),r(s),s)\big)\,ds+\sum_{k=1}^m\int_0^t g_k(x(s),r(s),s)\,dB_k(s),$$
--   and let $M(t)=x(t)-x_0-\int_0^tF(s)\,ds$ be its continuous martingale part. Then for all $0\le a\le b$,
--   $$\mathbb E\,|M(b)-M(a)|^2=\mathbb E\int_a^b\sum_{k=1}^m|g_k(x(v),r(v),v)|^2\,dv .$$
--
--   This is the Itô isometry used in the proof of Lemma 3.4 (inequality (3.15)) to control the diffusion part of the sampling error $x(t)-x(\delta_t)$.
--
--   **Formalization Note** The solution is packaged as `IsSol S f u g τ x₀ x J` with Itô-integral components $J_k$; $M$ is `martC` from the definition file `You2015_Asymp_Lib_Base`. Both sides are lower Lebesgue integrals of extended nonnegative reals.
-- source:
--   S. You, W. Liu, J. Lu, X. Mao, Q. Qiu, Stabilization of hybrid systems by feedback control based on discrete-time state observations, SIAM J. Control Optim. 53(2) (2015) 905-925; also S. You, PhD thesis, Univ. of Strathclyde, 2015, Ch. 4, Lemma 3.4, proof of inequality (3.15)

import Mathlib
import Definitions.hex_3b.hex_bb.Def_You2015_Asymp_Lib_Base

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open You2015.Shared You2015.Asymp

namespace You2015.Asymp.Lib
theorem sampling_martingale_isometry {Ω : Type*} [MeasurableSpace Ω] {n m N : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : HybridSetup P m N Γ r₀}
    {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {J : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsSol S f u g τ x₀ x J) {a b : ℝ≥0} (hab : a ≤ b) :
    ∫⁻ ω, ‖martC S f u τ x₀ x b ω - martC S f u τ x₀ x a ω‖ₑ ^ 2 ∂P =
      ∫⁻ ω, ∫⁻ v in Set.Ioc (a : ℝ) b,
        ∑ k, ‖g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k‖ₑ ^ 2 ∂volume ∂P := by sorry
end You2015.Asymp.Lib
