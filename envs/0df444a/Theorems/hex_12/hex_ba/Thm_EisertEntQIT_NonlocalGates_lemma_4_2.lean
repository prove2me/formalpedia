-- Prove2me | Theorems.hex_12.hex_ba.Thm_EisertEntQIT_NonlocalGates_lemma_4_2
-- name    : EisertEntQIT.NonlocalGates.lemma_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:09:24.565925+00:00
-- url     : https://prove2.me/theorems/12ba9501-222b-52df-9c76-465811c52397
-- title:
--   Lemma 4.2 — two ebits and two bits in each direction suffice for every two-qubit gate, and the state swapper needs all of them
-- statement:
--   Let Alice (party 0) and Bob (party 1) each hold one qubit. Then:
--
--   1. (sufficiency) for every unitary $V$ on $\mathbb C^2\otimes\mathbb C^2$ there is an LOCC protocol that implements $V$ in the sense of Eq. (4.1) from two ebits shared by Alice and Bob and sends exactly two bits from Alice to Bob and two bits from Bob to Alice;
--   2. (the bound cannot be made smaller: communication) every LOCC protocol that implements the state swapper $|\psi\rangle_A|\varphi\rangle_B\mapsto|\varphi\rangle_A|\psi\rangle_B$, from any initial state $\omega$ of the auxiliary systems, sends at least two bits in each direction;
--   3. (the bound cannot be made smaller: entanglement) every LOCC protocol that implements the state swapper from $e$ shared ebits has $e\ge2$.
--
--   Differences from the source:
--   - reading: "a general two-bit gate" → every unitary V on ℂ² ⊗ ℂ², one qubit held by each party; reason: the proof teleports Alice's qubit to Bob, applies the gate and teleports back, for an arbitrary two-qubit unitary
--   - reading: "This upper bound cannot be made smaller" → the state swapper needs at least two bits in each direction (for every initial auxiliary state ω) and at least two shared ebits; reason: the proof saturates the bound with the state swapper (p. 81, Fig. 4.4); stating it for this gate gives the book's witness
--   - reading: resources of a non-local implementation (Eq. (4.1)) not formally defined → protocols = finite sequences of local trace-preserving operations and one-bit messages (`Protocol`), bits counted per direction (`bitsFromTo`), ebits = an initial auxiliary state that is a product of e maximally entangled pairs with work qubits in |0⟩ (`ebitState`); reason: the thesis counts exactly these resources (pp. 77, 80) and reads "e ebits" as a product of e maximally entangled pairs (p. 83); every finite-round LOCC protocol with bit messages has this form
--   - generalization: ebits shared by two parties → the entanglement lower bound also covers pairings in which both halves of an ebit belong to the same party; reason: every pairing of two different parties is an instance, and a locally held pair only adds protocols
--   - encoding: "two bits … and two shared ebits are sufficient" → exactly two ebits (`Fin 2`) and exactly two bits each way; reason: a protocol with fewer messages can be padded with messages that are ignored, so "at most" and "exactly" are equivalent
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Lemma 4.2, p. 81

import Mathlib
import Definitions.hex_05.hex_f5.Def_EisertEntQIT_NonlocalGates_controlledGate
import Definitions.hex_5e.hex_99.Def_EisertEntQIT_NonlocalGates_Protocol
import Definitions.hex_f1.hex_7e.Def_EisertEntQIT_NonlocalGates_Implements

open Matrix
open scoped ComplexOrder

namespace EisertEntQIT.NonlocalGates

/-- Lemma 4.2 (p. 81), Eisert, arXiv:quant-ph/0610253v1: two bits of classical communication in
both directions and two shared ebits are sufficient for the non-local implementation of a general
two-qubit gate (one qubit held by Alice, party `0`, one by Bob, party `1`). This upper bound cannot
be made smaller: the state swapper `|ψ⟩_A |φ⟩_B ↦ |φ⟩_A |ψ⟩_B` needs two bits in each direction
and two ebits.

* Sufficiency: for every unitary `V` on `ℂ² ⊗ ℂ²` some protocol with two shared ebits implements
  `V` (Eq. (4.1)) and sends exactly two bits from Alice to Bob and two bits from Bob to Alice.
* Tightness, communication: every protocol implementing the state swapper, from any initial
  auxiliary state `ω`, sends at least two bits in each direction.
* Tightness, entanglement: every protocol implementing the state swapper from `e` shared ebits
  has `e ≥ 2`. -/
theorem lemma_4_2 :
    (∀ V ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ,
      ∃ (m : ℕ) (pr : Fin 2 → Fin 2 × Fin 2) (P : Protocol (Fin 2) (Fin 2 × EbitAnc 2 m)),
        (∀ k, (pr k).1 ≠ (pr k).2) ∧ Implements V (ebitState pr m) P ∧
          bitsFromTo P 0 1 = 2 ∧ bitsFromTo P 1 0 = 2) ∧
    (∀ (A : Type) [Fintype A] [DecidableEq A] (ω : Matrix (Fin 2 → A) (Fin 2 → A) ℂ)
        (P : Protocol (Fin 2) (Fin 2 × A)),
      IsDensity ω → Implements swapGate ω P → 2 ≤ bitsFromTo P 0 1 ∧ 2 ≤ bitsFromTo P 1 0) ∧
    (∀ (e m : ℕ) (pr : Fin e → Fin 2 × Fin 2) (P : Protocol (Fin 2) (Fin 2 × EbitAnc e m)),
      Implements swapGate (ebitState pr m) P → 2 ≤ e) := by sorry

end EisertEntQIT.NonlocalGates
