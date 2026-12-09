-- Prove2me | Theorems.hex_1d.hex_00.Thm_DupuisDecoupling_Coding_theorem_2_4
-- name    : DupuisDecoupling.Coding.theorem_2_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:51:33.184881+00:00
-- url     : https://prove2.me/theorems/1d00342a-64e7-5dc5-a9c4-6db4979f1696
-- title:
--   Theorem 2.4 (Fully quantum AEP; corrected: $\eta=2^{-\frac12H_{\min}(A|B)_\rho}+2^{\frac12H_{\max}(A|B)_\rho}+1$)
-- statement:
--   Let $\rho^{AB}$ be a density operator, $\varepsilon>0$, $\eta=2^{-\frac12H_{\min}(A|B)_\rho}+2^{\frac12H_{\max}(A|B)_\rho}+1$ and $n\in\mathbb N$, $n\ge1$. Then $\eta\le2\sqrt{|A|}+1$, and if $n\ge\frac85\log\frac2{\varepsilon^2}$,
--   $$\frac1nH^\varepsilon_{\min}(A^n|B^n)_{\rho^{\otimes n}}\ge H(A|B)_\rho-4\log\eta\,\sqrt{\frac{\log(2/\varepsilon^2)}{n}}.$$
--   Logarithms are base 2; $H^\varepsilon_{\min}$ uses the ball $\mathfrak B(\rho,\varepsilon)$ of the thesis.
--
--   Differences from the source:
--   - correction: η ⩽ 2^{−½H_min(A|B)_ρ} + 2^{½H_max(A|B)_ρ} + 1 ⩽ 2√|A| + 1, with η free below that value → η = 2^{−½H_min(A|B)_ρ} + 2^{½H_max(A|B)_ρ} + 1, together with the clause η ⩽ 2√|A| + 1; reason: read literally the claim is false: for η < 1 the term −4 log η √(…) is positive, and as η → 0 the right-hand side tends to +∞ while the left-hand side is finite for ε < 1 (e.g. ρ a product pure state, n large). The cited source [TCR08] states the bound for η equal to (or at least) this value; the bound is decreasing in η ⩾ 1, so the stated case implies every larger η. Excluded cases: η below the printed value, where the claim is false
--   - encoding: H_min(A|B)_ρ, H_max(A|B)_ρ and H^ε_min with values in the extended reals → EReal-valued hMin, hMax, smoothHMin; η computed in [0, ∞] by twoPow and converted with toReal; (1/n)·H^ε_min as an EReal product; reason: H_min and H_max of a density operator are finite, so η is a finite real; H^ε_min = +∞ exactly when 0 lies in the ball (ε ⩾ 1)
--   - encoding: n ∈ ℕ and 1/n → n ⩾ 1; reason: 1/n and Aⁿ are only meaningful for n ⩾ 1; excludes only the undefined case n = 0
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Theorem 2.4, p. 20

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_e4.hex_96.Def_DupuisDecoupling_Coding_Entropy

/-!
Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1, Theorem 2.4,
p. 20 (PDF 32), quoted from Tomamichel-Colbeck-Renner [TCR08].

"Theorem 2.4 (Fully Quantum Asymptotic Equipartition Property). Let ρ^{AB} be a density operator,
ε > 0, η ⩽ 2^{−½H_min(A|B)_ρ} + 2^{½H_max(A|B)_ρ} + 1 ⩽ 2√|A| + 1, and n ∈ ℕ. Then, if
n ⩾ (8/5) log(2/ε²), (1/n) H^ε_min(Aⁿ|Bⁿ)_{ρ^{⊗n}} ⩾ H(A|B)_ρ − 4 log η √(log(2/ε²)/n)."

Corrected reading of `η`: with `η` free below the printed value the claim is false (`η < 1` makes
`−4 log η √(…)` positive and `η → 0` sends the right-hand side to `+∞`). The statement takes
`η := 2^{−½H_min(A|B)_ρ} + 2^{½H_max(A|B)_ρ} + 1` (the value of [TCR08]; any larger `η` gives a
weaker bound) and keeps the printed inequality `η ⩽ 2√|A| + 1` as a separate clause. `H_min`,
`H_max` of a density operator are finite, so `η` is a finite real (`ENNReal.toReal`). Logarithms
are base 2. `n ⩾ 1`, since `1/n` and `Aⁿ` are only meaningful then.
-/

open scoped ENNReal

namespace DupuisDecoupling.Coding

/-- **Theorem 2.4 (fully quantum AEP; corrected: `η` equal to the printed bound).** For a density
operator `ρ^{AB}`, `ε > 0`, `η = 2^{−½H_min(A|B)_ρ} + 2^{½H_max(A|B)_ρ} + 1` and
`n ⩾ max(1, (8/5) log(2/ε²))`: `η ⩽ 2√|A| + 1` and
`(1/n) H^ε_min(Aⁿ|Bⁿ)_{ρ^{⊗n}} ⩾ H(A|B)_ρ − 4 log η √(log(2/ε²)/n)`. -/
theorem theorem_2_4 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (ε : ℝ) (hε : 0 < ε)
    (n : ℕ) (hn1 : 1 ≤ n) (hn : (8 / 5 : ℝ) * Real.logb 2 (2 / ε ^ 2) ≤ n) :
    let η : ℝ := (twoPow (-(((1 / 2 : ℝ) : EReal) * hMin ρ)) +
      twoPow (((1 / 2 : ℝ) : EReal) * hMax ρ) + 1).toReal
    η ≤ 2 * Real.sqrt (Fintype.card a) + 1 ∧
      ((condEntropy ρ - 4 * Real.logb 2 η * Real.sqrt (Real.logb 2 (2 / ε ^ 2) / n) : ℝ) : EReal)
        ≤ (((1 : ℝ) / n : ℝ) : EReal) * smoothHMin ε (tensorPowState ρ n) := by sorry

end DupuisDecoupling.Coding
