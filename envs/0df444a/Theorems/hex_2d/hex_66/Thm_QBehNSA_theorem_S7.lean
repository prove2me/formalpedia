-- Prove2me | Theorems.hex_2d.hex_66.Thm_QBehNSA_theorem_S7
-- name    : QBehNSA.theorem_S7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:15:44.685339+00:00
-- url     : https://prove2.me/theorems/2d663953-b119-5f7e-8f47-41390e6c99a4
-- title:
--   Theorem S7 — exact slice: $\{\alpha\in(1,2):p_\alpha\in\mathcal C_t\}=\{2-2/m:m\ge3\}$ for $t\in\{q,qa,qc\}$
-- statement:
--   For each $t\in\{q,qa,qc\}$ (four inputs, binary outputs),
--
--   $$
--   \{\alpha\in(1,2):p_\alpha\in\mathcal C_t\}=\{2-2/m:m=3,4,\dots\}. \tag{S14}
--   $$
--
--   Differences from the source:
--   - encoding: inputs $i,j\in\{1,2,3,4\}$, outputs $a,b\in\{0,1\}$, $p\in\mathbb R^{64}$ with the Euclidean topology → inputs `Fin 4` $=\{0,\dots,3\}$, outputs `Fin 2`, $p$ a function on `Fin 2 × Fin 2 × Fin 4 × Fin 4` with the product topology; reason: relabelling of the inputs; the product topology on $\mathbb R^{64}$ is the Euclidean topology
--   - encoding: an arbitrary complex Hilbert space in $\mathcal C_{qc}$ → a complete complex inner product space `H : Type` (universe 0); reason: every Hilbert space is unitarily equivalent to $\ell^2(I)$ for a set $I$ in `Type`, so the set is unchanged
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Theorem S7, p. 9, Eq. (S14)

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_28.hex_0b.Def_QBehNSA_Curve

namespace QBehNSA

/-- **Theorem S7 (Exact slice).** arXiv:2609.18865v1, Theorem S7, p. 9, Eq. (S14). For each
`t ∈ {q, qa, qc}` (four inputs, binary outputs),
`{α ∈ (1, 2) : p_α ∈ C_t} = {2 − 2/m : m = 3, 4, …}`. -/
theorem theorem_S7 (t : Model) :
    {α : ℝ | 1 < α ∧ α < 2 ∧ curve α ∈ Cmodel t (Fin 4) (Fin 4)} =
      {α : ℝ | ∃ m : ℕ, 3 ≤ m ∧ α = 2 - 2 / (m : ℝ)} := by sorry

end QBehNSA
