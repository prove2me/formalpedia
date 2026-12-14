-- Prove2me | Theorems.hex_1d.hex_f2.Thm_FTOneShotEnt_lemma_5_2_2
-- name    : FTOneShotEnt.lemma_5_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:54.878646+00:00
-- url     : https://prove2.me/theorems/1df2b81e-1cf0-5109-9ee9-22e5b7b82c72
-- title:
--   Lemma 5.2.2 — the relation $\gtrsim$ is transitive
-- statement:
--   Let $C_1,C_2,C_3$ be circuits with $C_2\gtrsim C_1$ and $C_3\gtrsim C_2$. Then $C_3\gtrsim C_1$.
--
--   The relation $\tilde C\gtrsim_{(\Lambda,\lambda)}C$ says that every noisy execution of $\tilde C$ under local stochastic Pauli noise of strength $\tilde p$ equals a noisy execution of $C$ under local stochastic Pauli noise of strength $\Lambda\tilde p^{\lambda}$; transitivity lets a constant number of circuit moves be chained, with composed constants.
--
--   Differences from the source:
--   - encoding: circuits C_1, C_2, C_3 → circuits on a common set of qubits; reason: the moves chained in the paper keep the qubits (Lemma 7.1.1 is stated separately)
--   - reading: F ▷◁ C = F' ▷◁ C' (equality of noisy executions) → equality of the CPTP maps on all qubits, measurement record discarded (measured qubits keep |x⟩); reason: the proofs compare circuit actions ignoring the classical outcomes (p. 45) and Definition 4.1.1 compares CPTP maps
--   - encoding: random Pauli fault with Pr[W ⊆ supp F] ≤ p^|W|, p ∈ [0,1] → measurable fault-valued map on a probability space, inequality for every real p, 0 ≤ p ≤ 1 where the strength is quantified; reason: same random variables; for p ≥ 1 the inequality holds for every fault
-- source:
--   arXiv:2604.05870v1, Lemma 5.2.2, p. 47

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves
open MeasureTheory

namespace FTOneShotEnt

/-- Lemma 5.2.2 (arXiv:2604.05870v1, p. 47): the relation `≳` is transitive: if `C₂ ≳ C₁` and
`C₃ ≳ C₂`, then `C₃ ≳ C₁`. -/
theorem lemma_5_2_2 {V : Type*} [Fintype V] [DecidableEq V] (C₁ C₂ C₃ : Circuit V)
    (Λ₁ lam₁ Λ₂ lam₂ : ℝ) (h₂₁ : Gtrsim Λ₁ lam₁ C₂ C₁) (h₃₂ : Gtrsim Λ₂ lam₂ C₃ C₂) :
    ∃ Λ lam : ℝ, Gtrsim Λ lam C₃ C₁ := by sorry

end FTOneShotEnt
