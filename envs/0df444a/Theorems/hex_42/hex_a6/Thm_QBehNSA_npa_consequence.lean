-- Prove2me | Theorems.hex_42.hex_a6.Thm_QBehNSA_npa_consequence
-- name    : QBehNSA.npa_consequence
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:16:45.605514+00:00
-- url     : https://prove2.me/theorems/42a6d200-b898-524c-a299-0f2289610c8e
-- title:
--   NPA consequence — every finite NPA level $\mathcal Q_\ell$ contains a tail interval of the curve, strictly contains $\mathcal C_{qc}$ and differs from $\mathcal C_{qa}$
-- statement:
--   For every level $\ell\ge1$ of the Navascués–Pironio–Acín hierarchy of the four-input binary scenario:
--
--   1. $\mathcal Q_\ell$ is the projection of a finite semidefinite feasibility set, and it is semialgebraic;
--   2. $\mathcal C_{qc}\subseteq\mathcal Q_\ell$;
--   3. there is $\beta_\ell\in(1,2)$ with $p_\alpha\in\mathcal Q_\ell$ for all $\alpha\in(\beta_\ell,2)$, and every such $\alpha$ not of the form $2-2/m$ has $p_\alpha\notin\mathcal C_{qc}$;
--   4. hence $\mathcal Q_\ell\ne\mathcal C_{qc}$ (the containment is strict) and $\mathcal Q_\ell\ne\mathcal C_{qa}$.
--
--   No finite level of the hierarchy characterizes these sets exactly.
--
--   Differences from the source:
--   - encoding: inputs $i,j\in\{1,2,3,4\}$, outputs $a,b\in\{0,1\}$, $p\in\mathbb R^{64}$ with the Euclidean topology → inputs `Fin 4` $=\{0,\dots,3\}$, outputs `Fin 2`, $p$ a function on `Fin 2 × Fin 2 × Fin 4 × Fin 4` with the product topology; reason: relabelling of the inputs; the product topology on $\mathbb R^{64}$ is the Euclidean topology
--   - encoding: an arbitrary complex Hilbert space in $\mathcal C_{qc}$ → a complete complex inner product space `H : Type` (universe 0); reason: every Hilbert space is unitarily equivalent to $\ell^2(I)$ for a set $I$ in `Type`, so the set is unchanged
--   - encoding: finite Boolean combinations of polynomial equations and inequalities with arbitrary real coefficients → the points whose sign vector under finitely many real polynomials lies in a given set of sign vectors; reason: a Boolean combination is decided by the signs of its polynomials, and each sign vector is a conjunction of sign conditions; the same sets
--   - reading: "the standard complete NPA hierarchy [5]", level $\mathcal Q_\ell$, not restated in the paper → the level-$\ell$ moment-matrix set of Ref. [5] with the outcome-1 projectors $a_i,b_j$ as letters, words of length $\le\ell$, entries identified modulo $a_i^2=a_i$, $b_j^2=b_j$, $a_ib_j=b_ja_i$; reason: Ref. [5] (Navascués–Pironio–Acín 2008) defines the hierarchy this way; outcome-0 operators are $I-A_i$, $I-B_j$, as in Sec. S1
--   - encoding: $\Gamma_{u,v}=\Gamma_{u',v'}$ whenever $u^\dagger v$ and $u'^\dagger v'$ reduce to the same normal form → $\Gamma_{u,v}=y(\text{normal form of }u^\dagger v)$ for some function $y$, with the probabilities written through $y$; reason: the same matrices; for $\ell\ge1$ the entries $\Gamma_{\emptyset,\emptyset}$, $\Gamma_{a_i,b_j}$, $\Gamma_{\emptyset,a_i}$, $\Gamma_{\emptyset,b_j}$ exist and equal the values of $y$ used
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Section S7, p. 11; Eq. (17), p. 4

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_28.hex_0b.Def_QBehNSA_Curve
import Definitions.hex_9d.hex_30.Def_QBehNSA_Semialgebraic
import Definitions.hex_8d.hex_d5.Def_QBehNSA_NPA

namespace QBehNSA

/-- **NPA consequence.** arXiv:2609.18865v1, Section S7, p. 11 (Eq. (17), p. 4). For every finite
level `ℓ ≥ 1` of the NPA hierarchy of the four-input binary scenario: `Q_ℓ` is the projection of a
finite semidefinite feasibility set and is semialgebraic; it contains `C_qc`; there is
`β_ℓ ∈ (1, 2)` with `p_α ∈ Q_ℓ` for all `α ∈ (β_ℓ, 2)`, and every such `α` that is not of the form
`2 − 2/m` gives `p_α ∉ C_qc`; hence `Q_ℓ` strictly contains `C_qc` and is not equal to `C_qa`. -/
theorem npa_consequence (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    HasSDPRepresentation (NPALevel ℓ) ∧ IsSemialgebraic (NPALevel ℓ) ∧
      Cqc (Fin 4) (Fin 4) ⊆ NPALevel ℓ ∧
      (∃ β : ℝ, 1 < β ∧ β < 2 ∧ ∀ α : ℝ, β < α → α < 2 →
        curve α ∈ NPALevel ℓ ∧
          ((∀ m : ℕ, α ≠ 2 - 2 / (m : ℝ)) → curve α ∉ Cqc (Fin 4) (Fin 4))) ∧
      NPALevel ℓ ≠ Cqc (Fin 4) (Fin 4) ∧ NPALevel ℓ ≠ Cqa (Fin 4) (Fin 4) 2 2 := by sorry

end QBehNSA
