-- Prove2me | Theorems.hex_16.hex_20.Thm_QLSSimOpt_proposition_4_1
-- name    : QLSSimOpt.proposition_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:24.949972+00:00
-- url     : https://prove2.me/theorems/162091f4-167f-5732-a74c-2536a9d4dbd7
-- title:
--   Proposition 4.1 — Algorithm 2 prepares a unit Ψ with (⟨0|_A ⊗ I)Ψ = βu + h, Ph = 0, β ∈ [1/32, 1], using O(κ) / O(κ/s) queries
-- statement:
--   There is an absolute constant $C>0$ such that for every $d\ge1$, $a$, $\kappa\ge2$ and $\hat s>0$ there is one oracle circuit on $A\otimes G\otimes D$ (any number of qubits in $A$) such that, for every Hermitian invertible $A\in\mathbb C^{d\times d}$ with $\|A\|\le1$, $\|A^{-1}\|\le\kappa$, unit $b$, exact $(1,a,0)$-block-encoding $U_A$ and $U_b$ with $U_b|0\rangle=|b\rangle$, satisfying $3s/8\le\hat s\le5s/2$ ($s=\|A^{-1}b\|$): $|\Psi\rangle=\mathrm{Prep}\,|0\rangle$ is a unit vector with $(\langle0|_A\otimes I_{GD})|\Psi\rangle=\beta|u\rangle+|h\rangle$, $P|h\rangle=0$, $\beta\in[1/32,1]$ real (10) (as vectors of the embedded $G\otimes\mathbb C^d$), and the circuit uses at most $C\kappa$ matrix queries, at most $C\kappa/s$ vector queries and at most $C(\kappa(a+1)+(\kappa/s)(n+1))$ extra gates, $n=\lceil\log_2 d\rceil$.
--
--   Differences from the source:
--   - reading: O(·) / Ω(·) bounds and "absolute constant" → one absolute constant (C > 0, or c > 0 for Ω) chosen before every parameter and before the instance; reason: standard absolute-constant reading of the asymptotic notation (pp. 6-33); never a per-parameter constant
--   - reading: "Algorithm 2 prepares …" → there is one oracle circuit, fixed from d, a, κ, ŝ before the instance, with these properties; reason: Algorithm 2 is such a circuit; the proposition asserts its guarantees
--   - encoding: (⟨0|_A ⊗ I)Ψ = β|u⟩ + |h⟩ with h ∈ H_GD → the A-zero amplitudes of Ψ equal the embedding of βu + h into the 2 + n qubits of G ⊗ D (zero on padding states); reason: h is a vector of G ⊗ C^d (p. 11); data-register convention
--   - reading: C^d stored on a ⌈log₂ d⌉-qubit data register with zero amplitudes on unused basis states (§2.1, p. 6); Definition 2.1 for d not a power of two left implicit → `dataEmb d` places index j at the bit string of j; `IsBlockEncOn`: U unitary, α > 0, δ ≥ 0, the signal-zero block maps the embedded C^d and the unused basis states each into itself, and ‖A − α·(block on C^d)‖ ≤ δ; `IsStatePrepOn`: U_b|0ⁿ⟩ = |b⟩ zero-padded; reason: the paper does not say what the block does on padding states; for d = 2ⁿ the invariance clause is empty and this is literally Definition 2.1 and Problem 2.2
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Proposition 4.1, p. 11

import Mathlib
import Definitions.hex_d8.hex_c1.Def_QLSSimOpt_QueryModel
import Definitions.hex_b7.hex_6f.Def_QLSSimOpt_Transducer

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Proposition 4.1 (kernel-component preparation; Algorithm 2), arXiv:2609.33686v1, p. 11. There is
an absolute `C` such that for all `d ≥ 1`, `a`, `κ ≥ 2`, `ŝ > 0` there is one oracle circuit on
`A ⊗ G ⊗ D` such that for every normalized Hermitian input (`‖A‖ ≤ 1`, `‖A⁻¹‖ ≤ κ`, unit `b`, exact
`(1, a, 0)`-block-encoding `U_A`, `U_b|0⟩ = |b⟩`) with `3s/8 ≤ ŝ ≤ 5s/2`, `s = ‖A⁻¹b‖`, the state
`|Ψ⟩ = Prep|0⟩` is a unit vector with `(⟨0|_A ⊗ I_GD)|Ψ⟩ = β|u⟩ + |h⟩`, `P|h⟩ = 0`, `β ∈ [1/32, 1]`
(10), and the circuit uses at most `Cκ` matrix queries, `Cκ/s` vector queries and
`C(κ(a+1) + (κ/s)(n+1))` extra gates (`n = ⌈log₂ d⌉`). -/
theorem proposition_4_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ (d a : ℕ) (κ ŝ : ℝ), 1 ≤ d → 2 ≤ κ → 0 < ŝ →
      ∃ (nA : ℕ) (Prep : QLSCircuit a (Nat.clog 2 d) (nA + (2 + Nat.clog 2 d))),
        (Prep.queries .mat : ℝ) ≤ C * κ ∧
        ∀ (A : Matrix (Fin d) (Fin d) ℂ) (b : EuclideanSpace ℂ (Fin d))
          (UA : Matrix (Qubits a × Qubits (Nat.clog 2 d)) (Qubits a × Qubits (Nat.clog 2 d)) ℂ)
          (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ),
          A.IsHermitian → IsUnit A → specNorm A ≤ 1 → specNorm A⁻¹ ≤ κ → ‖b‖ = 1 →
          IsBlockEncOn (dataEmb d) 1 0 UA A → IsStatePrepOn (dataEmb d) Ub b →
          3 * ‖act A⁻¹ b‖ / 8 ≤ ŝ → ŝ ≤ 5 * ‖act A⁻¹ b‖ / 2 →
            ‖act (Prep.mat (qlsOrc UA Ub)) (zeroKet _)‖ = 1 ∧
            (∃ (β' : ℝ) (h : EuclideanSpace ℂ (Fin 4 × Fin d)),
              act (kerP κ A) h = 0 ∧ 1 / 32 ≤ β' ∧ β' ≤ 1 ∧
              (WithLp.toLp 2 fun y => act (Prep.mat (qlsOrc UA Ub)) (zeroKet _)
                  (Fin.append (zeroBits nA) y) : EuclideanSpace ℂ (Qubits (2 + Nat.clog 2 d))) =
                embedVec (gdEmb d) ((β' : ℂ) • targetU κ A b + h)) ∧
            (Prep.queries .vec : ℝ) ≤ C * κ / ‖act A⁻¹ b‖ ∧
            (Prep.gates : ℝ) ≤ C * (κ * (a + 1) + κ / ‖act A⁻¹ b‖ * (Nat.clog 2 d + 1)) := by sorry

end QLSSimOpt
