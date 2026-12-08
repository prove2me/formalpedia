-- Prove2me | Theorems.hex_0a.hex_46.Thm_QLSSimOpt_lemma_6_5
-- name    : QLSSimOpt.lemma_6_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:52.288559+00:00
-- url     : https://prove2.me/theorems/0a46de85-e9dc-52e2-bd30-0599a63a4560
-- title:
--   Lemma 6.5 — pointwise vector-query lower bound: Q_b(𝒜, I) = Ω(κ/ŝ) on every input with a fixed eigenvector e ⊥ b, A⁻¹b
-- statement:
--   There are absolute constants $\varepsilon_v>0$ and $c>0$ such that for every $\kappa\ge4$, $1\le\hat s\le\kappa$, every dimension $d$ and number $a$ of signal qubits, every algorithm $\mathcal A$ that solves the Hermitian promise class of Theorem 6.1 (dimension $d$, exact $(1,a,0)$-block-encodings) with success probability at least $2/3$ and conditional trace-distance error at most $\varepsilon_v$, and every input $I=(A,b,U_A,U_b)$ of that class with $\|A^{-1}b\|\in[\hat s/2,3\hat s/2]$ and a unit vector $e$ orthogonal to $b$ and to $A^{-1}b$ with $Ae=\kappa^{-1}e$ (properties 1 and 3 of Proposition 6.4, so every $I_z$ qualifies): $Q_b(\mathcal A,I)\ge c\kappa/\hat s$, the largest number of vector queries in any run of $\mathcal A$ on $I$ itself.
--
--   Differences from the source:
--   - generalization: "Let I_z be any input from Proposition 6.4" → every input of the class with ‖A⁻¹b‖ ∈ [ŝ/2, 3ŝ/2] and a unit eigenvector e (eigenvalue κ⁻¹) orthogonal to b and A⁻¹b, in every dimension d and for every a; reason: the proof (pp. 28-29) uses only these properties; every I_z has them (Proposition 6.4, items 1 and 3)
--   - reading: O(·) / Ω(·) bounds and "absolute constant" → one absolute constant (C > 0, or c > 0 for Ω) chosen before every parameter and before the instance; reason: standard absolute-constant reading of the asymptotic notation (pp. 6-33); never a per-parameter constant
--   - reading: "quantum algorithm" with queries, extra one- and two-qubit gates and qubits (§2.3, p. 8; Section 6, p. 25) → `QueryAlg`: a finite tree of extra gates (any one- or two-qubit unitary), queries (U_A, U_b, their adjoints, each possibly controlled by one wire; one query each), single-wire computational-basis measurements selecting the subtree, and leaves with a classical flag and output wires; Q_A, Q_b = `queries` = the largest count in any run of positive probability on the given oracles; extra gates = `maxGates` (largest over all root-to-leaf paths); qubits = `N`; reason: the resource conventions of §2.3 and the run-wise query counts of Section 6; adaptive algorithms with intermediate measurements and heralded flags are all instances
--   - reading: C^d stored on a ⌈log₂ d⌉-qubit data register with zero amplitudes on unused basis states (§2.1, p. 6); Definition 2.1 for d not a power of two left implicit → `dataEmb d` places index j at the bit string of j; `IsBlockEncOn`: U unitary, α > 0, δ ≥ 0, the signal-zero block maps the embedded C^d and the unused basis states each into itself, and ‖A − α·(block on C^d)‖ ≤ δ; `IsStatePrepOn`: U_b|0ⁿ⟩ = |b⟩ zero-padded; reason: the paper does not say what the block does on padding states; for d = 2ⁿ the invariance clause is empty and this is literally Definition 2.1 and Problem 2.2
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Lemma 6.5, p. 28

import Mathlib
import Definitions.hex_12.hex_f4.Def_QLSSimOpt_Problem

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Lemma 6.5 (pointwise vector-query lower bound), arXiv:2609.33686v1, p. 28. There are absolute
`ε_v > 0` and `c > 0` such that for every `κ ≥ 4`, `1 ≤ ŝ ≤ κ`, every dimension `d` and number `a` of
signal qubits, every algorithm `𝒜` solving the Hermitian promise class of Theorem 6.1 with
conditional trace-distance error at most `ε_v`, and every input `I` of the class with
`‖A⁻¹b‖ ∈ [ŝ/2, 3ŝ/2]` and a unit vector `e` orthogonal to `b` and `A⁻¹b` with `Ae = κ⁻¹e` (properties 1
and 3 of Proposition 6.4, so every `I_z` qualifies): `Q_b(𝒜, I) ≥ cκ/ŝ`, counting only vector
queries, in runs on `I` itself. -/
theorem lemma_6_5 :
    ∃ εv c : ℝ, 0 < εv ∧ 0 < c ∧
      ∀ (κ ŝ : ℝ) (d a : ℕ) (𝒜 : QLSAlg a (Nat.clog 2 d)), 4 ≤ κ → 1 ≤ ŝ → ŝ ≤ κ →
        SolvesHermClass 𝒜 κ ŝ εv →
        ∀ (A : Matrix (Fin d) (Fin d) ℂ) (b : EuclideanSpace ℂ (Fin d))
          (UA : Matrix (Qubits a × Qubits (Nat.clog 2 d)) (Qubits a × Qubits (Nat.clog 2 d)) ℂ)
          (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ)
          (e : EuclideanSpace ℂ (Fin d)),
          InHermClass κ ŝ A b UA Ub → ŝ / 2 ≤ ‖act A⁻¹ b‖ → ‖act A⁻¹ b‖ ≤ 3 * ŝ / 2 →
          ‖e‖ = 1 → inner ℂ e b = 0 → inner ℂ e (act A⁻¹ b) = 0 →
          act A e = ((κ⁻¹ : ℝ) : ℂ) • e →
            c * κ / ŝ ≤ (𝒜.queries (qlsOrc UA Ub) .vec : ℝ) := by sorry

end QLSSimOpt
