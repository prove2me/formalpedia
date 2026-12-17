-- Prove2me | Theorems.hex_17.hex_9f.Thm_ThermalMPSChain_lemma_6_4
-- name    : ThermalMPSChain.lemma_6_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:48:26.867479+00:00
-- url     : https://prove2.me/theorems/179ffee5-a4a1-5eff-a7b1-8bd0e0680211
-- title:
--   Lemma 6.4 — I + cP = Σ_± |s_±⟩⟨s_±| ⊗ (I + c_± P_[2,n]) with |c_±| = |c|
-- statement:
--   Let $c\in[-1,1]$ and let $P=P_1\otimes P_2\otimes\cdots\otimes P_{n+1}$ be a Pauli string on $n+1$ qubits. Then
--   $$I+cP=\sum_\pm|s_\pm\rangle\langle s_\pm|\otimes(I+c_\pm P_{[2,n+1]}),$$
--   where $|s_\pm\rangle$ are orthogonal single-qubit stabilizer states that are eigenvectors of $P_1$, $c_\pm$ are reals with $|c_\pm|=|c|$, and $P_{[2,n+1]}=P_2\otimes\cdots\otimes P_{n+1}$.
--
--   Differences from the source:
--   - encoding: a chain of n ≥ 1 qubits → a chain of n + 1 qubits, n ≥ 0; reason: the first qubit is split off (`pinFirst`, `Fin.tail`); same instances
--   - reading: |s_±⟩ are the orthogonal eigenstates of P₁ → |s_±⟩ are two orthogonal single-qubit stabilizer states, each an eigenvector of P₁; reason: for P₁ ≠ I the eigenstates are stabilizer states (½(I ± P₁) = |s_±⟩⟨s_±|); for P₁ = I every vector is an eigenvector and the proof takes any orthogonal stabilizer pair
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Lemma 6.4, p. 16 (PDF p. 18)

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
set_option autoImplicit false

open scoped BigOperators Matrix Nat

namespace ThermalMPSChain

open Classical

/-- **Lemma 6.4.** arXiv:2602.13386v2, Lemma 6.4, p. 16.

On a chain of `n + 1` qubits, let `c ∈ [-1, 1]` and let `P = P₁ ⊗ P₂ ⊗ ⋯ ⊗ P_{n+1}` be a Pauli
string. Then there are two orthogonal single-qubit stabilizer states `|s₊⟩, |s₋⟩`, both
eigenvectors of `P₁`, and reals `c₊, c₋` with `|c₊| = |c₋| = |c|`, such that
`I + cP = ∑_± |s_±⟩⟨s_±| ⊗ (I + c_± P_{[2,n+1]})`, `P_{[2,n+1]} = P₂ ⊗ ⋯ ⊗ P_{n+1}`.

**Formalization Note.** The chain length is `n + 1 ≥ 1`. For a one-qubit chain, `P_{[2,1]}` is the
empty string, and `I + c_± P_{[2,1]}` is the `1 × 1` matrix `1 + c_±`. -/
theorem lemma_6_4 (n : ℕ) (c : ℝ) (hc : |c| ≤ 1) (p : Fin (n + 1) → Fin 4) :
    ∃ (sp sm : Fin 6) (cp cm : ℝ),
      (∑ x, star (stabVec sp x) * stabVec sm x = 0) ∧
      (∃ μ : ℂ, (pauli (p 0)).mulVec (stabVec sp) = μ • stabVec sp) ∧
      (∃ μ : ℂ, (pauli (p 0)).mulVec (stabVec sm) = μ • stabVec sm) ∧
      |cp| = |c| ∧ |cm| = |c| ∧
      1 + (c : ℂ) • pauliString p =
        pinFirst sp (1 + (cp : ℂ) • pauliString (Fin.tail p)) +
          pinFirst sm (1 + (cm : ℂ) • pauliString (Fin.tail p)) := by sorry

end ThermalMPSChain
