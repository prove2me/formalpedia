-- Prove2me | Theorems.hex_2d.hex_71.Thm_DoubleDiagonal_corollary_2
-- name    : DoubleDiagonal.corollary_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:24:16.776722+00:00
-- url     : https://prove2.me/theorems/2d717474-193a-5071-b14b-3b8fa8359b20
-- title:
--   Corollary 2 — derivatives of the experimental steady state at ε = 0
-- statement:
--   Under Assumption 2, for every $a>0$ and $\alpha_L\in(0,1)$, the experimental steady state $\varepsilon\mapsto(s^*_C(\varepsilon),s^*_T(\varepsilon))$ is differentiable at $\varepsilon=0$ (within $\varepsilon\ge0$) with $ds^*_C/d\varepsilon=(-B_1A_{22}+B_2A_{12})/\det J$ (66) and $ds^*_T/d\varepsilon=(-B_2A_{11}+B_1A_{21})/\det J$ (67), where $A_{ij}$ (Lemma 8), $B_i$ (Lemma 9) and $\det J=A_{11}A_{22}-A_{12}A_{21}$ are evaluated at the $\varepsilon=0$ steady state. Differentiability is a conclusion, not a hypothesis.
--
--   Differences from the source:
--   - reading: derivative d/dε at ε = 0 → derivative within ε ≥ 0 (HasDerivWithinAt … (Set.Ici 0) 0); reason: Assumption 2(iv) restricts the treatment size to ε ≥ 0, so the derivative at 0 is one-sided
--   - encoding: the steady state (asserted unique in §3.3, used in §A.5) → a chosen solution (Classical.epsilon) of the steady-state equations in the physical range; reason: Lean needs one value; it is the paper's steady state whenever that is unique, as the paper asserts
-- source:
--   arXiv:2610.41294v1, Corollary 2, p. 23 (PDF 23)

import Mathlib
import Definitions.hex_f8.hex_aa.Def_DoubleDiagonal_SingleExperiment

namespace DoubleDiagonal

/-- Corollary 2 (arXiv:2610.41294v1, p. 23).  Under Assumption 2, the experimental steady
state `ε ↦ (s*_C(ε), s*_T(ε))` is differentiable at `ε = 0` (from the right, as `ε ≥ 0`) with
`ds*_C/dε = (−B₁A₂₂ + B₂A₁₂)/det J` (66) and `ds*_T/dε = (−B₂A₁₁ + B₁A₂₁)/det J` (67), where
`A_ij` (Lemma 8), `B_i` (Lemma 9) and `det J = A₁₁A₂₂ − A₁₂A₂₁` are evaluated at the `ε = 0`
steady state. -/
theorem corollary_2 (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    let sC := expSC a αL 0
    let sT := expST a αL 0
    let D := a + sC + sT
    let A11 := -1 - (a + sT) / D ^ 2
    let A12 := sC / D ^ 2
    let A21 := sT / D ^ 2
    let A22 := -1 - (a + sC) / D ^ 2
    let B1 := sC * sT / (2 * D ^ 2)
    let B2 := -(sT * (a + sC)) / (2 * D ^ 2)
    let detJ := A11 * A22 - A12 * A21
    HasDerivWithinAt (fun ε => expSC a αL ε) ((-B1 * A22 + B2 * A12) / detJ) (Set.Ici 0) 0 ∧
    HasDerivWithinAt (fun ε => expST a αL ε) ((-B2 * A11 + B1 * A21) / detJ) (Set.Ici 0) 0 := by sorry

end DoubleDiagonal
