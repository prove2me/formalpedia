-- Prove2me | Theorems.hex_31.hex_91.Thm_OnlineRealSampling_Exact_Aux_part4_time
-- name    : OnlineRealSampling.Exact.Aux.part4_time
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:16:54.890523+00:00
-- url     : https://prove2.me/theorems/3191b2c1-1d5c-5ae9-ae98-5a9a4da83eba
-- title:
--   Theorem 1.2: running time for efficient oracles
-- statement:
--   For every polynomial $g$ there is a constant $K$ such that, for Algorithm 2 with $\epsilon=0$, word size $w\ge1$, any admissible environment, and every iteration $i\ge1$ at which all possible oracles have cost functions $C_i$ that are efficient with polynomial $g$, the expected running time of iteration $i$ is at most
--
--   $$K\,\mathbb E\big[C_i(X_i,i)+\log(X_i)\,C_i(X_i,X_i)\big].$$
--
--   **Formalization Note** Machines, oracles, fair bits and Algorithm 2 are those of the mission's definition files (`Def_OnlineRealSampling_Exact_*`).
-- source:
--   Draper–Harris–Saad, Online Random Sampling with Real Probabilities, STOC 2027 submission #103, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/103.pdf, Theorem 1.2, item 5, proof on pp. 15–16

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.Aux

/-- Theorem 1.2, clause 5: expected running time of iteration `i` of Algorithm 2 (`ε = 0`) for
efficient oracles. -/
theorem part4_time :
∀ g : Polynomial ℝ, ∃ K : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ (Ξ : Type) [MeasurableSpace Ξ]
        (μ : Measure Ξ) [IsProbabilityMeasure μ] (env : Ξ → List ℕ → CDFOracle)
        (Cb : Ξ → List ℕ → ℝ → ℝ → ℝ), AdmissibleEnv env →
        (∀ h x ν, Measurable (fun ξ => Cb ξ h x ν)) → ∀ i : ℕ, 1 ≤ i →
        (∀ ξ h, h.length = i - 1 →
          CostBound w (env ξ h).toOracleAccess (Cb ξ h) ∧ Efficient g (Cb ξ h)) →
        ∫⁻ p, iterResource w 0 env (fun r => r.usage.time) i p ∂(onlineMeasure μ) ≤
          ENNReal.ofReal K * ∫⁻ p, iterCostTerm w 0 env Cb i p ∂(onlineMeasure μ) := by sorry

end OnlineRealSampling.Exact.Aux
