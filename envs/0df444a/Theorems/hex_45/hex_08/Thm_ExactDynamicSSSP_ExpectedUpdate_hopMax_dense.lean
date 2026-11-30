-- Prove2me | Theorems.hex_45.hex_08.Thm_ExactDynamicSSSP_ExpectedUpdate_hopMax_dense
-- name    : ExactDynamicSSSP.ExpectedUpdate.hopMax_dense
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:30:48.268199+00:00
-- url     : https://prove2.me/theorems/45082c8c-efd4-5d6a-a0c0-b568a07e94f8
-- title:
--   Dense maximum hop count $\mathbb E_jH_*=O(\log^2 n)$
-- statement:
--   Let $H_*=\max_xH_x$ be the largest hop count of the certified shortest-path tree from $s$, under $\mathcal G_{n,j}$ with independent $U[0,C)$ weights.
--
--   **Claim.** For fixed $C>0$ there are $K>0$ and $n_0$ such that for all $n\ge n_0$, all $s$ and all $j$ with $512\,n\log n\le j\le N$,
--
--   $$\mathbb E_jH_*\le K\log^2n.$$
--
--   In the paper this follows from the light-arc short-path estimate (Lemma 6.9) and the path-weight tail (11); it gives Theorem 6.5.
-- source:
--   Liang–Chen–Zhang, STOC 2027 submission #223, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/223.pdf, proof of Theorem 6.5, p. 12

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate

/-- Dense maximum hop count: for `j ≥ 512 n log n`, `𝔼_j H_* = O(log² n)`. -/
theorem hopMax_dense (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (s : Fin n) (j : ℕ),
      512 * n * Real.log n ≤ (j : ℝ) → j ≤ numPairs n →
        ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂(gnm n C j) ≤ ENNReal.ofReal (K * Real.log n ^ 2) := by sorry

end ExactDynamicSSSP.ExpectedUpdate
