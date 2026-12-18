-- Prove2me | Theorems.hex_04.hex_b9.Thm_DoubleDiagonal_lemma_7
-- name    : DoubleDiagonal.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:25:19.622966+00:00
-- url     : https://prove2.me/theorems/04b91204-3b6d-54aa-8e9f-80819f975e06
-- title:
--   Lemma 7 — experimental steady state at ε = 0
-- statement:
--   Under Assumption 2, for every $a>0$ and $\alpha_L\in(0,1)$, let $D=(a+\sqrt{a^2+4a})/2$, $N=D+1$, $\phi=D/N$. Then $D=(a+\sqrt a\sqrt{a+4})/2$, $N=(a+2+\sqrt a\sqrt{a+4})/2$; $((1-\alpha_L)\phi,\alpha_L\phi)$ is an experimental steady state at $\varepsilon=0$ and every experimental steady state at $\varepsilon=0$ equals it (48); $\phi=\hat s_C$; and $D_1=D_2=a+\phi$ at this point.
--
--   Differences from the source:
--   - reading: "the experimental steady states at ε = 0 are (48)" → (48) is an experimental steady state (0 ≤ s_C ≤ 1 − α_L, 0 ≤ s_T ≤ α_L, F₁ = F₂ = 0) and every such steady state equals it; reason: the steady state of §7.2 lies in the physical range; existence and uniqueness are both what "are" asserts
--   - reading: the steady-state inventory ŝ of the single-type market → a chosen s ∈ [0, 1] solving the balance equation (globalSteadyState); reason: the steady state (4) in the physical range; the statement proves that it equals the closed form, so the choice is immaterial
-- source:
--   arXiv:2610.41294v1, Lemma 7, p. 21 (PDF 21)

import Mathlib
import Definitions.hex_b5.hex_2e.Def_DoubleDiagonal_SingleGlobal
import Definitions.hex_f8.hex_aa.Def_DoubleDiagonal_SingleExperiment

namespace DoubleDiagonal

/-- Lemma 7 (arXiv:2610.41294v1, p. 21).  Under Assumption 2, at `ε = 0` let
`D = (a + √(a² + 4a))/2 = (a + √a √(a + 4))/2`, `N = D + 1 = (a + 2 + √a √(a + 4))/2` and
`φ = D/N`.  Then the experimental steady state at `ε = 0` is `s*_C = (1 − α_L) φ`,
`s*_T = α_L φ` (48): this pair is an experimental steady state and every experimental steady
state equals it.  Moreover `φ = ŝ_C` and `D₁ = D₂ = a + φ` there. -/
theorem lemma_7 (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    let D := (a + Real.sqrt (a ^ 2 + 4 * a)) / 2
    let N := D + 1
    let φ := D / N
    D = (a + Real.sqrt a * Real.sqrt (a + 4)) / 2 ∧
    N = (a + 2 + Real.sqrt a * Real.sqrt (a + 4)) / 2 ∧
    IsExpSteadyState a αL 0 ((1 - αL) * φ) (αL * φ) ∧
    (∀ sC sT : ℝ, IsExpSteadyState a αL 0 sC sT → sC = (1 - αL) * φ ∧ sT = αL * φ) ∧
    φ = hatSC a ∧
    denomTreated a 0 ((1 - αL) * φ) (αL * φ) = a + φ ∧
    denomControl a ((1 - αL) * φ) (αL * φ) = a + φ := by sorry

end DoubleDiagonal
