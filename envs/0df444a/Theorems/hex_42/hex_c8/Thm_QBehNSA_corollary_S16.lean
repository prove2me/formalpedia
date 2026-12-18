-- Prove2me | Theorems.hex_42.hex_c8.Thm_QBehNSA_corollary_S16
-- name    : QBehNSA.corollary_S16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:13:53.133159+00:00
-- url     : https://prove2.me/theorems/42c8b4a9-8756-5f9f-b1ec-e428427425b0
-- title:
--   Corollary S16 — nonsemialgebraicity is inherited by every scenario with $n_A,n_B\ge4$ inputs and $m_A,m_B\ge2$ outputs
-- statement:
--   For every fixed $n_A,n_B\ge4$ and $m_A,m_B\ge2$, each of the three corresponding quantum correlation sets $\mathcal C_q(n_A,n_B;m_A,m_B)$, its closure $\mathcal C_{qa}$, and the commuting-operator set $\mathcal C_{qc}$ (projection-valued measures commuting across parties) is nonsemialgebraic as a subset of $\mathbb R^{m_Am_Bn_An_B}$.
--
--   Differences from the source:
--   - encoding: an arbitrary complex Hilbert space in $\mathcal C_{qc}$ → a complete complex inner product space `H : Type` (universe 0); reason: every Hilbert space is unitarily equivalent to $\ell^2(I)$ for a set $I$ in `Type`, so the set is unchanged
--   - encoding: finite Boolean combinations of polynomial equations and inequalities with arbitrary real coefficients → the points whose sign vector under finitely many real polynomials lies in a given set of sign vectors; reason: a Boolean combination is decided by the signs of its polynomials, and each sign vector is a conjunction of sign conditions; the same sets
--   - encoding: inputs $1,\dots,n$ and outputs $0,\dots,m-1$ → inputs `Fin n`, outputs `Fin m`, coordinates $(a,b,i,j)$; reason: relabelling
--   - reading: "the three corresponding quantum correlation sets" with $m_A,m_B$ outputs; the paper defines $\mathcal C_{qc}$ only for binary outputs → $\mathcal C_{qc}$ with projection-valued measures $E^a_i$, $G^b_j$ summing to $I$, commuting across parties; reason: the standard commuting-operator model; for two outputs it is the binary model of Sec. S1 ($A^0=I-A$), and the proof's merging of outcomes uses projection-valued measures
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Corollary S16, p. 13

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_9d.hex_30.Def_QBehNSA_Semialgebraic

namespace QBehNSA

/-- **Corollary S16 (Inheritance by larger scenarios).** arXiv:2609.18865v1, Corollary S16,
p. 13. For every fixed `n_A, n_B ≥ 4` inputs and `m_A, m_B ≥ 2` outputs, each of the three
corresponding quantum correlation sets `C_q`, `C_qa = closure C_q` and `C_qc` (projection-valued
measures commuting across parties) in `ℝ^(m_A m_B n_A n_B)` is nonsemialgebraic. -/
theorem corollary_S16 (nA nB mA mB : ℕ) (hnA : 4 ≤ nA) (hnB : 4 ≤ nB) (hmA : 2 ≤ mA)
    (hmB : 2 ≤ mB) :
    ¬ IsSemialgebraic (Cq (Fin nA) (Fin nB) mA mB) ∧
      ¬ IsSemialgebraic (Cqa (Fin nA) (Fin nB) mA mB) ∧
      ¬ IsSemialgebraic (CqcPVM (Fin nA) (Fin nB) mA mB) := by sorry

end QBehNSA
