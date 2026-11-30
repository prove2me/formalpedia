-- Prove2me | Theorems.hex_3b.hex_d5.Thm_InvariantMoneySecurity_Decomposition_Infra_qpt_double
-- name    : InvariantMoneySecurity.Decomposition.Infra.qpt_double
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:46:11.916249+00:00
-- url     : https://prove2.me/theorems/3bd5a958-8821-5cd2-811b-16959cbf74a3
-- title:
--   Uniform QPT families can run twice on a classical input
-- statement:
--   Let $B$ be a uniform quantum polynomial-time family of circuits with $i(n)$ input and $o(n)$ output qubits. Then there is a uniform quantum polynomial-time family $A$ with $i(n)$ input and $2\,o(n)$ output qubits such that, for every $n$ and every computational-basis input $a\in\{0,1\}^{i(n)}$,
--   $$A_n\bigl(|a\rangle\langle a|\bigr)=B_n\bigl(|a\rangle\langle a|\bigr)\otimes B_n\bigl(|a\rangle\langle a|\bigr).$$
--
--   That is, on a classical input one can run $B$ twice independently. This is the construction of the measure-first forger from a preparation algorithm in the proof of Theorem 6.5.
--
--   **Formalization Note** Families are `QPT i o` (concrete local-gate circuits with polynomial size, polynomial-time Turing-machine generators of the circuit structure, and polynomial-time approximations of all gate entries); the tensor product is `kronSplit`.
-- source:
--   Schmiedel and Yu, Anchoring the Security of Invariant Quantum Money, STOC 2027 submission #164, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/164.pdf, proof of Theorem 6.5 (p. 28): 'let A(p,|x>) run B(p,x) twice independently'

import Definitions.hex_36.hex_6d.Def_InvariantMoneySecurity_Decomposition_RegisterOps
set_option autoImplicit false

namespace InvariantMoneySecurity.Decomposition.Infra
open InvariantMoneySecurity.Decomposition

/-- Uniform QPT families are closed under running twice on a classical input: on every
computational-basis input the new family outputs the tensor square of the old output. -/
theorem qpt_double {i o : ℕ → ℕ} (B : QPT i o) :
    ∃ A : QPT i (fun n => o n + o n), ∀ n (a : Bits (i n)),
      A.run n (ketbra (basisVector a)) =
        kronSplit (B.run n (ketbra (basisVector a))) (B.run n (ketbra (basisVector a))) := by sorry

end InvariantMoneySecurity.Decomposition.Infra
