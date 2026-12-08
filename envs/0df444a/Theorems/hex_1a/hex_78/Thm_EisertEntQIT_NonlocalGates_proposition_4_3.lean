-- Prove2me | Theorems.hex_1a.hex_78.Thm_EisertEntQIT_NonlocalGates_proposition_4_3
-- name    : EisertEntQIT.NonlocalGates.proposition_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:09:18.748265+00:00
-- url     : https://prove2.me/theorems/1a789002-6f99-5775-a5da-36da16d95b4b
-- title:
--   Proposition 4.3 — two shared ebits and four bits are necessary and sufficient for a non-local three-party Toffoli gate
-- statement:
--   Let Alice (party 0) and Bob (party 1) hold the control qubits and Charles (party 2) the target qubit of a quantum Toffoli gate. Then:
--
--   1. (sufficiency) there is an LOCC protocol that implements the Toffoli gate in the sense of Eq. (4.1) from two shared ebits, each shared by two different parties, and sends four bits of classical communication in total;
--   2. (necessity of communication) every LOCC protocol that implements the Toffoli gate, from any initial state $\omega$ of the auxiliary systems, sends at least four bits in total;
--   3. (necessity of entanglement) every LOCC protocol that implements the Toffoli gate from $e$ shared ebits has $e\ge2$.
--
--   Differences from the source:
--   - reading: resources of a non-local implementation (Eq. (4.1)) not formally defined → protocols = finite sequences of local trace-preserving operations and one-bit messages (`Protocol`), classical communication counted in total (`totalBits`), ebits = an initial auxiliary state that is a product of e maximally entangled pairs with work qubits in |0⟩ (`ebitState`), the pairs arbitrary; reason: the thesis counts these resources (pp. 77, 83), reads "two ebits" as a product of two maximally entangled pairs (p. 83) and allows the pairs to be other than Alice–Charles and Bob–Charles (footnote 3); every finite-round LOCC protocol with bit messages has this form
--   - reading: "necessary" → the communication lower bound holds for every protocol implementing the Toffoli gate from any initial auxiliary state ω; the entanglement lower bound is e ≥ 2 for every protocol implementing it from e shared ebits; reason: Eq. (4.1) allows any ω, and the thesis measures entanglement in ebits
--   - generalization: ebits shared by two parties → the entanglement lower bound also covers pairings in which both halves of an ebit belong to the same party; reason: every pairing of two different parties is an instance, and a locally held pair only adds protocols
--   - encoding: "two shared ebits and four bits … are sufficient" → exactly two ebits (`Fin 2`) and exactly four bits; reason: a protocol with fewer messages can be padded with messages that are ignored, so "at most" and "exactly" are equivalent
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 4.3, p. 82

import Mathlib
import Definitions.hex_05.hex_f5.Def_EisertEntQIT_NonlocalGates_controlledGate
import Definitions.hex_5e.hex_99.Def_EisertEntQIT_NonlocalGates_Protocol
import Definitions.hex_f1.hex_7e.Def_EisertEntQIT_NonlocalGates_Implements

open Matrix
open scoped ComplexOrder

namespace EisertEntQIT.NonlocalGates

/-- Proposition 4.3 (p. 82), Eisert, arXiv:quant-ph/0610253v1: two shared ebits and four bits of
classical communication are necessary and sufficient for the local implementation of a non-local
three-party quantum Toffoli gate (Alice, party `0`, and Bob, party `1`, hold the control qubits;
Charles, party `2`, the target qubit).

* Sufficiency: some protocol with two shared ebits, each between two different parties,
  implements the Toffoli gate (Eq. (4.1)) and sends four bits of classical communication.
* Necessity of the communication: every protocol implementing the Toffoli gate, from any initial
  auxiliary state `ω`, sends at least four bits.
* Necessity of the entanglement: every protocol implementing the Toffoli gate from `e` shared
  ebits has `e ≥ 2`. -/
theorem proposition_4_3 :
    (∃ (m : ℕ) (pr : Fin 2 → Fin 3 × Fin 3) (P : Protocol (Fin 3) (Fin 2 × EbitAnc 2 m)),
      (∀ k, (pr k).1 ≠ (pr k).2) ∧ Implements toffoli (ebitState pr m) P ∧ totalBits P = 4) ∧
    (∀ (A : Type) [Fintype A] [DecidableEq A] (ω : Matrix (Fin 3 → A) (Fin 3 → A) ℂ)
        (P : Protocol (Fin 3) (Fin 2 × A)),
      IsDensity ω → Implements toffoli ω P → 4 ≤ totalBits P) ∧
    (∀ (e m : ℕ) (pr : Fin e → Fin 3 × Fin 3) (P : Protocol (Fin 3) (Fin 2 × EbitAnc e m)),
      Implements toffoli (ebitState pr m) P → 2 ≤ e) := by sorry

end EisertEntQIT.NonlocalGates
