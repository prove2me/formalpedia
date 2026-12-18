-- Prove2me | Theorems.hex_12.hex_48.Thm_InfoPotentialQIC_lemma_6_3
-- name    : InfoPotentialQIC.lemma_6_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:03.32557+00:00
-- url     : https://prove2.me/theorems/12486e64-235c-5224-bd08-552277e4fca3
-- title:
--   Lemma 6.3 — correctness on input 11 separates $\xi$ from $\eta$ and $\zeta$
-- statement:
--   Let $0\le\varepsilon<1/2$ and let $\Pi$ be a valid safe protocol computing AND with worst-case error at most $\varepsilon$, Bob producing the output. For unitaries $U_A,U_B$ whose corrected vectors (as in Lemma 6.2) satisfy $\|\eta-\zeta\|_2\le2\delta$, $\delta=\sqrt{6I_0}$, $I_0=\mathrm{QIC}(\Pi,\mu_0)$, let $\gamma=1-2\sqrt{\varepsilon(1-\varepsilon)}$ and $\omega=\langle\xi|\zeta\rangle$. Then $\gamma>0$,
--   $$|\langle\eta|\xi\rangle|\le1-\gamma,\qquad|\omega|\le1-\gamma+2\delta,$$
--   $\|\xi-\eta\|_2\ge\sqrt{2\gamma}$ and $\|\xi-\zeta\|_2\ge\max\{0,\sqrt{2\gamma}-2\delta\}$. If $I_0\le\gamma^2/96$, then $\operatorname{Re}\omega\le|\omega|\le1-\gamma/2$ and $\|\xi-\zeta\|_2\ge\sqrt\gamma$.
--
--   Differences from the source:
--   - encoding: safe protocol: input registers kept unchanged and used only as controls (Definition 2.7) → `SafeProtocol`: input-controlled isometries U_x (Alice), U_y (Bob) on the workspaces and a y-controlled final POVM; its QIC and its worst-case error are those of the pure protocol `toPure` (input registers adjoined, Σ_x |x⟩⟨x| ⊗ U_x); reason: a safe protocol is exactly a pure protocol whose isometries have this block form; same instances
--   - reading: log (base unspecified) in S, I, QIC (Definition 2.1) → log₂ (bits); reason: Lemma 6.1 (1 − F ≤ I(X:B)) is false in nats (orthogonal pure states give 1 > ln 2); all statements are consistent in bits, the paper's convention for qubit counts
--   - generalization: the corrected workspace vectors of Lemma 6.2 → the vectors built from any unitaries U_A, U_B with ‖η − ζ‖ ≤ 2δ; reason: Lemma 6.2's unitaries satisfy ‖η − ζ‖ ≤ 2δ, so the Lean statement specializes to them; the bound |⟨η|ξ⟩| ≤ 1 − γ needs no hypothesis on U_A, U_B
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Lemma 6.3, p. 20

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Lemma 6.3, p. 20. Suppose the safe protocol of Lemma 6.2
computes AND with worst-case error at most `0 ≤ ε < 1/2`, Bob producing the output. For corrected
workspace vectors as in Lemma 6.2 (any unitaries `U_A`, `U_B` with `‖η − ζ‖ ≤ 2δ`,
`δ = √(6 I₀)`), let `γ = 1 − 2√(ε(1 − ε)) > 0` and `ω = ⟨ξ|ζ⟩`. Then `|⟨η|ξ⟩| ≤ 1 − γ`,
`|ω| ≤ 1 − γ + 2δ`, `‖ξ − η‖ ≥ √(2γ)`, `‖ξ − ζ‖ ≥ max{0, √(2γ) − 2δ}`; if `I₀ ≤ γ²/96`, then
`Re ω ≤ |ω| ≤ 1 − γ/2` and `‖ξ − ζ‖ ≥ √γ`. -/
theorem lemma_6_3 (ε : ℝ) (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (P : SafeProtocol Bool Bool Bool)
    (hP : P.IsValid) (hc : P.ComputesWithin AND ε)
    (UA : Matrix P.steps.finA P.steps.finA ℂ) (UB : Matrix P.steps.finB P.steps.finB ℂ)
    (hUA : IsUnitaryMat UA) (hUB : IsUnitaryMat UB)
    (hηζ : vnorm (P.corrected UA UB false true - P.corrected UA UB true false) ≤
      2 * Real.sqrt (6 * P.QIC mu0)) :
    0 < gammaErr ε ∧
    ‖braket (P.corrected UA UB false true) (P.corrected UA UB true true)‖ ≤ 1 - gammaErr ε ∧
    ‖braket (P.corrected UA UB true true) (P.corrected UA UB true false)‖ ≤
      1 - gammaErr ε + 2 * Real.sqrt (6 * P.QIC mu0) ∧
    Real.sqrt (2 * gammaErr ε) ≤
      vnorm (P.corrected UA UB true true - P.corrected UA UB false true) ∧
    max 0 (Real.sqrt (2 * gammaErr ε) - 2 * Real.sqrt (6 * P.QIC mu0)) ≤
      vnorm (P.corrected UA UB true true - P.corrected UA UB true false) ∧
    (P.QIC mu0 ≤ gammaErr ε ^ 2 / 96 →
      (braket (P.corrected UA UB true true) (P.corrected UA UB true false)).re ≤
          ‖braket (P.corrected UA UB true true) (P.corrected UA UB true false)‖ ∧
        ‖braket (P.corrected UA UB true true) (P.corrected UA UB true false)‖ ≤
          1 - gammaErr ε / 2 ∧
        Real.sqrt (gammaErr ε) ≤
          vnorm (P.corrected UA UB true true - P.corrected UA UB true false)) := by sorry

end InfoPotentialQIC
