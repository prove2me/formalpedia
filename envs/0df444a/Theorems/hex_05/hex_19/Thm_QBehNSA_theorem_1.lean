-- Prove2me | Theorems.hex_05.hex_19.Thm_QBehNSA_theorem_1
-- name    : QBehNSA.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:16:26.181237+00:00
-- url     : https://prove2.me/theorems/05195bfc-4f36-5134-8025-e93e6450c676
-- title:
--   Theorem 1 — exact intersection of the curve with $\mathcal C_q,\mathcal C_{qa},\mathcal C_{qc}$; none is semialgebraic or semianalytic at $p_2$
-- statement:
--   Write $\alpha_m=2-2/m$ for $m\ge3$. In the four-input, binary-output scenario, for each $t\in\{q,qa,qc\}$:
--
--   1. $\{\alpha\in(1,2):p_\alpha\in\mathcal C_t\}=\{2-2/m:m=3,4,\dots\}$ (Eq. (4));
--   2. $\mathcal C_t$ is not semialgebraic over $\mathbb R$;
--   3. $\mathcal C_t$ is not semianalytic at the classical behavior $p_2$;
--
--   and $p_2$ is classical local.
--
--   Differences from the source:
--   - encoding: inputs $i,j\in\{1,2,3,4\}$, outputs $a,b\in\{0,1\}$, $p\in\mathbb R^{64}$ with the Euclidean topology → inputs `Fin 4` $=\{0,\dots,3\}$, outputs `Fin 2`, $p$ a function on `Fin 2 × Fin 2 × Fin 4 × Fin 4` with the product topology; reason: relabelling of the inputs; the product topology on $\mathbb R^{64}$ is the Euclidean topology
--   - encoding: an arbitrary complex Hilbert space in $\mathcal C_{qc}$ → a complete complex inner product space `H : Type` (universe 0); reason: every Hilbert space is unitarily equivalent to $\ell^2(I)$ for a set $I$ in `Type`, so the set is unchanged
--   - encoding: finite Boolean combinations of polynomial equations and inequalities with arbitrary real coefficients → the points whose sign vector under finitely many real polynomials lies in a given set of sign vectors; reason: a Boolean combination is decided by the signs of its polynomials, and each sign vector is a conjunction of sign conditions; the same sets
--   - encoding: finitely many real analytic functions on an open $U\ni p_2$ whose signs, combined by a finite Boolean formula, describe $C\cap U$ → functions on $\mathbb R^{64}$ analytic on a neighbourhood of every point of $U$ and a set of sign vectors describing $C\cap U$; reason: values outside $U$ play no role and a Boolean formula on signs is a set of sign vectors
--   - reading: "the classical behavior $p_2$" → an explicit conjunct $p_2\in$ the Bell local set; reason: the phrase asserts that $p_2$ is classical; Proposition S9 (p. 10) proves it
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Theorem 1, p. 2, Eq. (4)

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_28.hex_0b.Def_QBehNSA_Curve
import Definitions.hex_0c.hex_19.Def_QBehNSA_LocalSet
import Definitions.hex_9d.hex_30.Def_QBehNSA_Semialgebraic

namespace QBehNSA

/-- **Theorem 1 (Exact intersection and local obstruction).** arXiv:2609.18865v1, Theorem 1,
p. 2, Eq. (4). In the four-input, binary-output scenario, for each `t ∈ {q, qa, qc}`:
`{α ∈ (1, 2) : p_α ∈ C_t} = {2 − 2/m : m = 3, 4, …}`; consequently `C_t` is not semialgebraic over
`ℝ`; moreover `C_t` is not semianalytic at the classical behavior `p₂` (and `p₂` is classical
local). -/
theorem theorem_1 :
    (∀ t : Model,
      {α : ℝ | 1 < α ∧ α < 2 ∧ curve α ∈ Cmodel t (Fin 4) (Fin 4)} =
          {α : ℝ | ∃ m : ℕ, 3 ≤ m ∧ α = 2 - 2 / (m : ℝ)} ∧
        ¬ IsSemialgebraic (Cmodel t (Fin 4) (Fin 4)) ∧
        ¬ IsSemianalyticAt (Cmodel t (Fin 4) (Fin 4)) (curve 2)) ∧
      curve 2 ∈ LocalSet (Fin 4) (Fin 4) 2 2 := by sorry

end QBehNSA
