-- Prove2me | Theorems.hex_45.hex_97.Thm_HeavyTailedNoise_Fradin_original_theorem31_constants
-- name    : HeavyTailedNoise.Fradin.original_theorem31_constants
-- status  : Proved
-- author  : @xiong-zx
-- created : 2026-11-27T06:53:44.768516+00:00
-- url     : https://prove2.me/theorems/4597a70d-e7f7-402e-b3fe-07eafe75be82
-- title:
--   Fradin et al. (arXiv v2), Theorem 3.1: first-order lower bound
-- statement:
--   For each noise exponent $1<p\le2$, a positive constant depending only on $p$ gives the lower bound
--   $$
--   c_p\left[(\sigma/\varepsilon)^{p/(p-1)}
--     +\bar L\Delta/\varepsilon^2
--     +(\bar L\Delta/\varepsilon^2)(\sigma/\varepsilon)^{p/[q(p-1)]}\right]
--   $$
--   on the minimax number of rounds for the source's zero-respecting first-order algorithms. The result allows $1\le q\le2$ and $K\ge1$ decisions per round evaluated with one common fresh sample. Here $\sigma$ is the noise scale, $\Delta$ the initial gap bound, $\bar L$ the averaged smoothness parameter, and $0<\varepsilon\le c_1\sqrt{\bar L\Delta}$ the stationarity tolerance with absolute $c_1>0$.
--
--   **Fidelity notes.** The formalization specifies the first queried slot for the source's batched stationarity criterion, counts rounds, and preserves the source's observed function values and stochastic gradients. It uses a common failure event for all slots. It verifies a C² realization and corrects the support index in Appendix C.2. The checked scope is limited to Theorem 3.1. See the [formalization contract](https://github.com/xiong-zx/heavy-tailed-noise-lean/blob/09dfb3cbe13aca0f791bea3ecb34d1943ae61340/docs/fradin-contract.md).
-- source:
--   Fradin, Sadiev, Condat and Richtárik, Theorem 3.1 and Appendices B–C, https://arxiv.org/abs/2512.18713v2. Formalization: https://github.com/xiong-zx/heavy-tailed-noise-lean/blob/09dfb3cbe13aca0f791bea3ecb34d1943ae61340/HeavyTailedNoise/Lower/Fradin/OriginalTheorem31.lean#L25-L38

import Definitions.hex_25.hex_38.Def_FradinV2Theorem31Model
open HeavyTailedNoise.Fradin
open scoped ENNReal
universe v

theorem HeavyTailedNoise.Fradin.original_theorem31_constants :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ p : ℝ, (1 < p ∧ p ≤ 2) →
      ∃ cₚ : ℝ, 0 < cₚ ∧
        ∀ (K : ℕ) (hK : 0 < K) (q L Δ σ ε : ℝ),
          (1 ≤ q ∧ q ≤ 2) → 0 < L → 0 < Δ → 0 < ε → 0 ≤ σ →
          ε ≤ c₁ * Real.sqrt (L*Δ) →
          ENNReal.ofReal (cₚ*((σ/ε)^tailExponent p + L*Δ/ε^2 +
            (L*Δ/ε^2)*(σ/ε)^(tailExponent p/q))) ≤
            observedSourceRoundComplexity.{0, v} K hK p q Δ σ L ε := by sorry
