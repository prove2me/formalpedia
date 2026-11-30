-- Prove2me | Theorems.hex_09.hex_dc.Thm_InvariantMoneySecurity_Decomposition_Infra_qpt_measure
-- name    : InvariantMoneySecurity.Decomposition.Infra.qpt_measure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:31.984125+00:00
-- url     : https://prove2.me/theorems/09dc9f3e-6668-537e-b1b9-1f66e646ee0d
-- title:
--   Uniform QPT families can measure their input first
-- statement:
--   Let $A$ be a uniform quantum polynomial-time family of circuits with $i(n)$ input and $o(n)$ output qubits. Then there is a uniform quantum polynomial-time family $A'$ with the same numbers of input and output qubits such that, for every $n$ and every operator $\rho$ on $i(n)$ qubits,
--   $$A'_n(\rho)=A_n\bigl(\mathcal M(\rho)\bigr),\qquad \mathcal M(\rho)=\sum_{a}\langle a|\rho|a\rangle\,|a\rangle\langle a|,$$
--   where $\mathcal M$ is the unrecorded measurement of the whole input in the computational basis.
--
--   This is the efficiency of the measure-first adversary $A\circ M$ of Definition 6.4, used in the proof of Theorem 6.7.
--
--   **Formalization Note** Families are `QPT i o` and $\mathcal M$ is `dephase`.
-- source:
--   Schmiedel and Yu, Anchoring the Security of Invariant Quantum Money, STOC 2027 submission #164, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/164.pdf, Definition 6.4 (p. 28) and proof of Theorem 6.7 (p. 29): 'the adversary A∘M is efficient'

import Definitions.hex_36.hex_6d.Def_InvariantMoneySecurity_Decomposition_RegisterOps
set_option autoImplicit false

namespace InvariantMoneySecurity.Decomposition.Infra
open InvariantMoneySecurity.Decomposition

/-- Uniform QPT families are closed under measuring the input first: some family computes
the old channel after an unrecorded computational-basis measurement of the whole input. -/
theorem qpt_measure {i o : ℕ → ℕ} (A : QPT i o) :
    ∃ A' : QPT i o, ∀ n (ρ : Matrix (Bits (i n)) (Bits (i n)) ℂ),
      A'.run n ρ = A.run n (dephase ρ) := by sorry

end InvariantMoneySecurity.Decomposition.Infra
