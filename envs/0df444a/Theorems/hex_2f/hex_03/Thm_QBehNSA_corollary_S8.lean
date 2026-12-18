-- Prove2me | Theorems.hex_2f.hex_03.Thm_QBehNSA_corollary_S8
-- name    : QBehNSA.corollary_S8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:13:21.005073+00:00
-- url     : https://prove2.me/theorems/2f0394bf-27a5-5c20-b361-4476ee3bd431
-- title:
--   Corollary S8 — every $C$ with $\mathcal C_q\subseteq C\subseteq\mathcal C_{qc}$ is nonsemialgebraic
-- statement:
--   Every set $C\subseteq\mathbb R^{64}$ with $\mathcal C_q\subseteq C\subseteq\mathcal C_{qc}$ is nonsemialgebraic (arbitrary real coefficients). In particular this holds for $\mathcal C_q$, $\mathcal C_{qa}$ and $\mathcal C_{qc}$.
--
--   Differences from the source:
--   - encoding: inputs $i,j\in\{1,2,3,4\}$, outputs $a,b\in\{0,1\}$, $p\in\mathbb R^{64}$ with the Euclidean topology → inputs `Fin 4` $=\{0,\dots,3\}$, outputs `Fin 2`, $p$ a function on `Fin 2 × Fin 2 × Fin 4 × Fin 4` with the product topology; reason: relabelling of the inputs; the product topology on $\mathbb R^{64}$ is the Euclidean topology
--   - encoding: an arbitrary complex Hilbert space in $\mathcal C_{qc}$ → a complete complex inner product space `H : Type` (universe 0); reason: every Hilbert space is unitarily equivalent to $\ell^2(I)$ for a set $I$ in `Type`, so the set is unchanged
--   - encoding: finite Boolean combinations of polynomial equations and inequalities with arbitrary real coefficients → the points whose sign vector under finitely many real polynomials lies in a given set of sign vectors; reason: a Boolean combination is decided by the signs of its polynomials, and each sign vector is a conjunction of sign conditions; the same sets
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Corollary S8, p. 10

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_9d.hex_30.Def_QBehNSA_Semialgebraic

namespace QBehNSA

/-- **Corollary S8.** arXiv:2609.18865v1, Corollary S8, p. 10. Every set `C ⊆ ℝ⁶⁴` with
`C_q ⊆ C ⊆ C_qc` is nonsemialgebraic (arbitrary real coefficients). In particular this holds for
`C_q`, `C_qa` and `C_qc`. -/
theorem corollary_S8 :
    (∀ C : Set (Behavior (Fin 4) (Fin 4) 2 2),
        Cq (Fin 4) (Fin 4) 2 2 ⊆ C → C ⊆ Cqc (Fin 4) (Fin 4) → ¬ IsSemialgebraic C) ∧
      ¬ IsSemialgebraic (Cq (Fin 4) (Fin 4) 2 2) ∧
      ¬ IsSemialgebraic (Cqa (Fin 4) (Fin 4) 2 2) ∧
      ¬ IsSemialgebraic (Cqc (Fin 4) (Fin 4)) := by sorry

end QBehNSA
