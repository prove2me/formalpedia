-- Prove2me | Theorems.hex_15.hex_41.Thm_QLSSimOpt_proposition_4_3
-- name    : QLSSimOpt.proposition_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:10.376533+00:00
-- url     : https://prove2.me/theorems/1541cbb5-aff7-574a-bb69-583c5f5706c9
-- title:
--   Proposition 4.3 — a Hermitian unitary U_H with a + O(1) signal qubits block-encodes H/α_H; each call costs O(1) queries and gates
-- statement:
--   There is an absolute constant $C$ such that for every $d\ge1$, $a$ and $\kappa\ge2$ there are an oracle circuit $U_H$ on $B\otimes G\otimes D$ with $b_q\le a+C$ signal qubits in $B$, and an oracle circuit for the controlled $U_H$ using at most $C$ clean ancillas, each with at most $C$ matrix queries, no vector query and at most $C$ extra gates, such that for every Hermitian $A\in\mathbb C^{d\times d}$ with $\|A\|\le1$ and every exact $(1,a,0)$-block-encoding $U_A$ of $A$: the unitary $U_H$ is Hermitian, $(\langle0|_B\otimes I_{GD})U_H(|0\rangle_B\otimes I_{GD})=H/\alpha_H$ with $\alpha_H=1+\kappa^{-1}$ (14) on the embedded $G\otimes\mathbb C^d$, and the second circuit implements controlled-$U_H$.
--
--   Differences from the source:
--   - reading: O(·) / Ω(·) bounds and "absolute constant" → one absolute constant (C > 0, or c > 0 for Ω) chosen before every parameter and before the instance; reason: standard absolute-constant reading of the asymptotic notation (pp. 6-33); never a per-parameter constant
--   - reading: "Each allowed call to U_H uses O(1) matrix queries and O(1) extra gates" → explicit circuits for U_H and for controlled U_H (clean ancillas ≤ C), each with ≤ C matrix queries, no vector query and ≤ C extra gates; circuits fixed from d, a, κ before A and U_A; reason: the allowed calls are U_H and its controlled version (Lemma 2.8, Proposition A.2); the construction (p. 14) is oracle-independent
--   - reading: (14) as an operator identity on BGD → the signal-zero block acts on every embedded vector of G ⊗ C^d as H/α_H (`ActsOnEmbeddedAs`); reason: data-register convention for d not a power of two; since U_H is Hermitian its block is Hermitian, so it also leaves the padding invariant; for d = 2ⁿ this is (14)
--   - reading: C^d stored on a ⌈log₂ d⌉-qubit data register with zero amplitudes on unused basis states (§2.1, p. 6); Definition 2.1 for d not a power of two left implicit → `dataEmb d` places index j at the bit string of j; `IsBlockEncOn`: U unitary, α > 0, δ ≥ 0, the signal-zero block maps the embedded C^d and the unused basis states each into itself, and ‖A − α·(block on C^d)‖ ≤ δ; `IsStatePrepOn`: U_b|0ⁿ⟩ = |b⟩ zero-padded; reason: the paper does not say what the block does on padding states; for d = 2ⁿ the invariance clause is empty and this is literally Definition 2.1 and Problem 2.2
--   - generalization: the upper-bound normalization (A Hermitian, ‖A‖ ≤ 1, ‖A⁻¹‖ ≤ κ, p. 7) → A Hermitian with ‖A‖ ≤ 1 and an exact (1, a, 0)-block-encoding U_A, invertibility and ‖A⁻¹‖ ≤ κ not assumed; reason: the construction (p. 14) and (14) use neither; every normalized input is an instance
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Proposition 4.3, p. 13

import Mathlib
import Definitions.hex_d8.hex_c1.Def_QLSSimOpt_QueryModel
import Definitions.hex_b7.hex_6f.Def_QLSSimOpt_Transducer

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Proposition 4.3 (block-encoding of the auxiliary matrix), arXiv:2609.33686v1, p. 13. There is an
absolute `C` such that for all `d ≥ 1`, `a` and `κ ≥ 2` there are a circuit `U_H` on `B ⊗ G ⊗ D`
(`bq ≤ a + C` signal qubits in `B`) and a circuit for the controlled `U_H` (at most `C` clean ancillas),
each with at most `C` matrix queries, no vector query and at most `C` extra gates, such that for every
Hermitian `A` with `‖A‖ ≤ 1` and every exact `(1, a, 0)`-block-encoding `U_A` of `A`, the unitary
`U_H` is Hermitian and `(⟨0|_B ⊗ I_GD) U_H (|0⟩_B ⊗ I_GD) = H/α_H`, `α_H = 1 + κ⁻¹` (14) (on the
embedded `G ⊗ ℂ^d`). -/
theorem proposition_4_3 :
    ∃ C : ℕ, ∀ (d a : ℕ) (κ : ℝ), 1 ≤ d → 2 ≤ κ →
      ∃ (bq r : ℕ) (cU : QLSCircuit a (Nat.clog 2 d) (bq + (2 + Nat.clog 2 d)))
        (cCU : QLSCircuit a (Nat.clog 2 d) ((1 + (bq + (2 + Nat.clog 2 d))) + r)),
        bq ≤ a + C ∧ r ≤ C ∧
        cU.queries .mat ≤ C ∧ cU.queries .vec = 0 ∧ cU.gates ≤ C ∧
        cCU.queries .mat ≤ C ∧ cCU.queries .vec = 0 ∧ cCU.gates ≤ C ∧
        ∀ (A : Matrix (Fin d) (Fin d) ℂ)
          (UA : Matrix (Qubits a × Qubits (Nat.clog 2 d)) (Qubits a × Qubits (Nat.clog 2 d)) ℂ)
          (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ),
          A.IsHermitian → specNorm A ≤ 1 → IsBlockEncOn (dataEmb d) 1 0 UA A →
            (cU.mat (qlsOrc UA Ub)).IsHermitian ∧
            ActsOnEmbeddedAs (gdEmb d) (zeroBlock (cU.mat (qlsOrc UA Ub)))
              ((((alphaH κ)⁻¹ : ℝ) : ℂ) • auxH κ A) ∧
            ImplementsClean (cCU.mat (qlsOrc UA Ub)) (ctrlMat (cU.mat (qlsOrc UA Ub))) := by sorry

end QLSSimOpt
