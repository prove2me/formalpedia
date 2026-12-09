-- Prove2me | Theorems.hex_0b.hex_7e.Thm_DupuisDecoupling_Coding_theorem_3_16
-- name    : DupuisDecoupling.Coding.theorem_3_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:21.267241+00:00
-- url     : https://prove2.me/theorems/0b7e0828-d37d-549c-9690-c87d408dbfa7
-- title:
--   Theorem 3.16 (destroying correlations): $2^k$ unitaries $U_i$ with $2^{-k}\sum_iU_i\cdot\rho^{AB}$ close to $\xi^A\otimes\rho^B$
-- statement:
--   Let $\rho^{AB}\in D(A\otimes B)$ and $\varepsilon>0$. For every $k\in\mathbb N$ with $k\le2H^\varepsilon_{\max}(A)_\rho+4\log(1/\varepsilon)+4$ there are $2^k$ distinct unitaries $U_1^A,\dots,U_{2^k}^A$ and a state $\xi^A\in D(A)$ such that
--   $$\Big\|2^{-k}\sum_{i=1}^{2^k}U_i^A\cdot\rho^{AB}-\xi^A\otimes\rho^B\Big\|_1\le3\times2^{\frac12[H^\varepsilon_{\max}(A)_\rho-H^\varepsilon_2(A|B)_\rho-k+2\log(1/\varepsilon)]}+2\sqrt{27\varepsilon}+24\varepsilon.$$
--   Logarithms base 2, unhalved trace norm.
--
--   Differences from the source:
--   - reading: there exists a set of 2^k unitaries, with k ⩽ 2H^ε_max(A)_ρ + 4 log(1/ε) + 4, and a ξ^A → for every natural k with k ⩽ 2H^ε_max(A)_ρ + 4 log(1/ε) + 4 there exist 2^k distinct unitaries (an injective family indexed by Fin (2^k)) and ξ^A; reason: k appears in the bound, which decreases in k, and the proof fixes k first (projector of dimension D ⩾ √2^k, 2^k Weyl operators); the existential reading in k would be implied by this one (take any admissible k)
--   - encoding: smooth entropies H^ε = max/min over 𝔅(ρ, ε), with ±∞ possible at the boundary, and 2^{x} → EReal-valued sSup/sInf of the EReal entropies; 2^x via twoPow : EReal → [0, ∞] (2^{−∞} = 0, 2^{+∞} = ∞); δ's in [0, ∞] and √δ = δ^{1/2} in [0, ∞]; reason: same values whenever the max/min is attained; EReal/ENNReal avoid junk values at H = ±∞ and never meet ∞ − ∞ (H^ε_max < +∞ and H^ε_2 > −∞ for ε > 0)
--   - encoding: unconditional H^ε_max(A), H^ε_2(A″) → the conditional quantities given a trivial system (toUnit, conditioning on Unit); reason: the thesis's convention: unconditional entropies condition on a trivial system (p. 19); the ball around ρ^A and around ρ^A ⊗ 1 correspond
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Theorem 3.16, p. 54

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_73.hex_e7.Def_DupuisDecoupling_Coding_Basic
import Definitions.hex_e4.hex_96.Def_DupuisDecoupling_Coding_Entropy

/-!
Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1,
Theorem 3.16, p. 54 (PDF 66).

"Theorem 3.16. Let ρ^{AB} ∈ D(A ⊗ B) be any quantum state. Then, for any ε > 0, there exists a set
of 2^k unitaries U_i^A, with k ⩽ 2H^ε_max(A)_ρ + 4 log(1/ε) + 4, and a ξ^A ∈ D(A) such that
‖2^{−k} Σ_{i=1}^{2^k} U_i^A · ρ^{AB} − ξ^A ⊗ ρ^B‖₁
  ⩽ 3 × 2^{½[H^ε_max(A)_ρ − H^ε_2(A|B)_ρ − k + 2 log(1/ε)]} + 2√(27ε) + 24ε."

Reading: `k` is any natural number with `k ⩽ 2H^ε_max(A)_ρ + 4 log(1/ε) + 4`, and the set of `2^k`
unitaries (an injective family indexed by `Fin (2^k)`) and `ξ^A` depend on `k`.
`U · ρ^{AB} = (U ⊗ 𝕀^B) ρ (U ⊗ 𝕀^B)†`. Entropies in `EReal` (`H^ε_max(A)_ρ` conditions on a trivial
system), `2^x` in `[0, ∞]`, logarithms base 2, unhalved trace norm.
-/

open Matrix
open scoped Kronecker ENNReal

namespace DupuisDecoupling.Coding

/-- **Theorem 3.16 (destroying correlations with `2^k` unitaries).** For a state `ρ^{AB}`,
`ε > 0` and every `k ∈ ℕ` with `k ⩽ 2H^ε_max(A)_ρ + 4 log(1/ε) + 4` there are `2^k` distinct
unitaries `U_1, …, U_{2^k}` on `A` and a state `ξ^A` with
`‖2^{−k} Σ_i U_i · ρ^{AB} − ξ^A ⊗ ρ^B‖₁ ⩽ 3·2^{½[H^ε_max(A)_ρ − H^ε_2(A|B)_ρ − k + 2 log(1/ε)]} + 2√(27ε) + 24ε`. -/
theorem theorem_3_16 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (ε : ℝ) (hε : 0 < ε)
    (k : ℕ) (hk : ((k : ℝ) : EReal) ≤
      2 * smoothHMax ε (toUnit (WildeQIT.partialTraceRight ρ)) +
        ((4 * Real.logb 2 (1 / ε) + 4 : ℝ) : EReal)) :
    ∃ (U : Fin (2 ^ k) → Matrix.unitaryGroup a ℂ) (ξ : Matrix a a ℂ),
      Function.Injective U ∧ WildeQIT.IsDensityOperator ξ ∧
      ENNReal.ofReal (WildeQIT.traceNorm
          ((((2 : ℂ) ^ k)⁻¹ • ∑ i, conjBy ((U i : Matrix a a ℂ) ⊗ₖ (1 : Matrix b b ℂ)) ρ) -
            ξ ⊗ₖ WildeQIT.partialTraceLeft ρ)) ≤
        3 * twoPow (((1 / 2 : ℝ) : EReal) *
            (smoothHMax ε (toUnit (WildeQIT.partialTraceRight ρ)) - smoothHTwo ε ρ -
              ((k : ℝ) : EReal) + ((2 * Real.logb 2 (1 / ε) : ℝ) : EReal))) +
          ENNReal.ofReal (2 * Real.sqrt (27 * ε) + 24 * ε) := by sorry

end DupuisDecoupling.Coding
