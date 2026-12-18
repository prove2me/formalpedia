-- Prove2me | Theorems.hex_1f.hex_11.Thm_ShortPathDequant_proposition_C_2
-- name    : ShortPathDequant.proposition_C_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:22:18.881572+00:00
-- url     : https://prove2.me/theorems/1f1162dc-b546-511d-9807-b4e776073e16
-- title:
--   One-sided bounded-search routine $\mathrm{SearchBounded}(U,\delta)$
-- statement:
--   Fix $k$, a rational $\eta\in(0,1)$ and $\delta\in(0,1/2)$. The routine $\mathrm{SearchBounded}(U,\delta)$ reads the instance, $\eta$, $U$ and $\delta$, but not $H_{\min}$. For every weighted MAX-$k$-CSP instance with at least one constraint and every rational $U\in[-W,0)$:
--
--   1. if $H_{\min}\le U$, it outputs an optimum assignment with probability at least $1-\delta$;
--   2. if $H_{\min}>U$, it outputs NULL on every run;
--   3. its worst-case running time is at most $2^{(1-c_\eta(U))n+o(n)}$, where $c_\eta(U)=\min\{c^{\mathrm{ball}}_\eta(U),c^{\mathrm{tail}}_\eta(U)\}$.
--
--   The $o(n)$ term is uniform over the instance and $U$ (fixed with $k,\eta,\delta$). This is the routine run at each stage of the loop of Theorem C.3.
--
--   Differences from the source:
--   - encoding: worst-case running time at most 2^{(1−c_η(U))n+o(n)} → the step count on every sample sequence is at most 2^{(1−c_η(U))n+f(n)}, with f = o(n) chosen before n, the instance and U (for fixed k, η, δ); reason: the uniformity in U is what Theorem C.3 uses; the explicit routine of the proof is the witness
--   - encoding: every weighted MAX-k-CSP instance → instances with m ≥ 1 constraints; reason: Σ, D, Λ_max and θ_η are undefined (0/0, empty maximum) when m = 0; the condition only excludes these undefined cases
--   - encoding: running time of a (randomized) algorithm → number of elementary steps of the explicit algorithm (one per evaluation of H with its test, one per enumerated point), defined on the random samples; reason: Lean has no machine model; under the standing poly(n) encoding assumption one step costs poly(n) time, absorbed by 2^{o(n)}
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Proposition C.2, p. 37 (PDF 39)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_03.hex_d0.Def_ShortPathDequant_CSP

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Proposition C.2** (One-sided bounded-search routine), arXiv:2604.12131v1, p. 37 (PDF 39).

Fix `k`, a rational `η ∈ (0, 1)` and `δ ∈ (0, 1/2)`. There is `f = o(n)` such that for every
weighted MAX-k-CSP instance with `m ≥ 1` constraints on `n` variables and every rational
`U ∈ [−W, 0)`, the routine `SearchBounded(U, δ)` (`searchBounded`, which reads the instance, `η`,
`U` and `δ` but not `H_min`) satisfies:
1. if `H_min ≤ U`, it outputs an optimum assignment with probability at least `1 − δ`;
2. if `H_min > U`, it outputs `NULL` on every run;
3. its running time is at most `2^{(1 − c_η(U))n + f(n)}` steps on every run. -/
theorem proposition_C_2 (k : ℕ) (η : ℚ) (hη0 : 0 < η) (hη1 : η < 1) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) :
    ∃ f : ℕ → ℝ, IsLittleON f ∧
      ∀ (n : ℕ) (I : WCSP n k), 0 < I.m → ∀ U : ℚ, -I.W ≤ U → U < 0 →
        (Hmin I.H ≤ U →
          ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (Z : ℕ → Ω → Cube n), IsUniformSource P Z →
            1 - δ ≤ P.real {ω | ∃ y, I.searchBounded η U δ (fun j => Z j ω) = some y ∧
              I.H y = Hmin I.H}) ∧
        ((U : ℝ) < Hmin I.H → ∀ z : ℕ → Cube n, I.searchBounded η U δ z = none) ∧
        ∀ z : ℕ → Cube n,
          (I.searchBoundedSteps η U δ z : ℝ) ≤ 2 ^ ((1 - I.cU η U) * n + f n) := by sorry

end ShortPathDequant
