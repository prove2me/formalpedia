-- Prove2me | Theorems.hex_39.hex_d8.Thm_QuantumUC_theorem_20
-- name    : QuantumUC.theorem_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:45.109271+00:00
-- url     : https://prove2.me/theorems/39d878b6-b18d-57c8-a72b-c7b7caf3ced0
-- title:
--   Theorem 20 — stand-alone security for corrupted Bob with a black-box, non-rewinding QPT simulator implies statistical quantum-UC emulation for corrupted Bob
-- statement:
--   Let $\pi$ be the two-party protocol with Alice's machine $A$ and Bob's machine $B$ (no ideal functionality), and $F$ a two-party functionality (identity distinct from Alice, Bob, `environment`, `adversary` and the internal identity `advInt`). Assume Alice takes no input and does not accept messages after sending her output. If there is a quantum-polynomial-time simulator `Sim*` such that, with `Adv` simulated as a black box without rewinding and its output used as the simulator's output, $\pi$ implements $F$ in the statistical quantum stand-alone model for corrupted Bob, then $\pi$ statistically quantum-UC-emulates $F$ in the case of corrupted Bob (Definition 3 with $C=\{Bob\}$ and the ideal protocol $\rho_F$).
--
--   Differences from the source:
--   - encoding: Hilbert spaces C^N with N countable, density operators P(H), superoperators = completely positive trace-preserving maps (p. 10) → operators as coefficient arrays Matrix N N ℂ; densities = published IsDensity; superoperators = published IsTraceClassChannel (linear on trace class, every finite ampliation maps density operators to density operators); reason: same objects: complete positivity is n-positivity for every finite n, and a CPTP map on P(H) extends uniquely to a linear map on trace class; no finite-dimensional cutoff
--   - encoding: network = set of machines with pairwise distinct identities, H_N = H_class ⊗ H_quant ⊗ ⨂_{id ∈ ids_N} H_state_id (p. 11) → Network := Str → Option MachineOp (machine by identity); basis labels of H_N are (class, quant, local state of every identity); reason: identities without a machine are never activated, their registers stay ε, so the execution and Pr[Exec_N(k,z)=1] are the paper's
--   - reading: network execution (p. 11) does not say what happens on an unparsable H_class content or a message to an identity without machine; corruption party (p. 12) on an unparsable content → nobody is activated and the post-step check resets H_class to (ε, environment, ε), H_quant to ε; the corruption party writes ε; reason: the paper's own reset rule for ill-formed messages; these contents never occur in executions of well-formed machines
--   - encoding: keywords are fixed but arbitrary distinct non-empty words; (id_sender, id_rcpt, m) is a bitstring (pp. 9, 11) → keyword n is 1^{n+1}; tuples of bitstrings are encoded by the injective prefix-free code tup (each bit doubled, components terminated by 01); reason: every statement is invariant under renaming the keywords and under changing the injective message encoding
--   - reading: quantum-polynomial-time: a uniform sequence of quantum circuits C_k implements E^(k) (p. 11, footnote 6) → IsQPT: a published poly-time generator writes, on (1^k, 1^L), a circuit over a finite universal gate set (published IsUniversalGateSet) that, with the registers encoded into L+1 qubits each, implements E^(k) on every density operator supported on register contents of length ≤ L; reason: a circuit acts on finitely many qubits while the registers are unbounded; this is polynomial time in k and in the length of the register contents, which makes Adv_dummy (forwarding messages of any length) quantum-polynomial-time as the paper asserts (p. 15)
--   - encoding: machines have superoperators as transition operators; protocols are sets of machines without the identities environment, adversary (pp. 11-12) → MachineOp := ℕ → Superop with the predicate IsMachine (quantified for Adv, Sim, Z) and IsProtocol (a hypothesis on given protocols); reason: Lean keeps the data and the validity conditions separate; the quantifiers range over exactly the machines of the paper
--   - reading: F_ROT behaves differently 'if A is corrupted' (Definition 9) → a Functionality has a machine for every corruption set C; ρ_F for C contains F(C) (idealProto π F C), and StatEmulatesFor C π (idealProto π F) is Definition 3 for C with this ideal protocol; reason: a machine of the model cannot observe corruption, so the corruption-dependent functionality is indexed by C
--   - reading: dummy-party (Definition 5) on a message that is neither (environment, id_P, m) nor (id_F, id_P, m) → sends nothing (ε); reason: Definition 5 does not cover it; sending nothing returns control to the environment, as in the dummy-adversary's absence
--   - reading: statistical quantum stand-alone model for corrupted Bob (p. 21): ∀ Adv ∃ Sim ∀ ρ_adv, trace distance of the joint outputs negligible → StandaloneSecureBobBB: real network {Alice, B^C, Adv, J}, ideal {Ã, B^C, F, Sim*, Adv at advInt, J}; ∀ Adv ∀ ρ_adv ∃ μ negligible ∀ two-outcome measurements {E, 1−E} of (Alice's output, Adv's output) ∀ k: |Pr_real − Pr_ideal| ≤ μ(k); reason: the trace distance is the supremum over two-outcome measurements; corrupting Bob and placing Adv at adversary is Adv acting for Bob
--   - reading: 'the simulator is QPT, simulates the adversary as a black box (its description does not otherwise depend on the adversary), does not rewind it, and outputs the state output by the simulated adversary' → ∃ one QPT machine Sim* (independent of Adv) exchanging messages with Adv run as a separate machine; Adv's output goes out directly; reason: a separate machine can only be talked to (black box) and cannot be rewound; its output is the simulator's output
--   - reading: 'Alice takes no input', 'Alice does not accept messages after sending her output' → NoInput A: Alice's reaction to (environment, Alice, m) does not depend on m; SilentAfterOutput A: a set of states entered with every output, in which every message is ignored; reason: behavioural conditions on Alice's machine
-- source:
--   arXiv:0910.2912v1, Theorem 20, p. 21

import Mathlib
import Definitions.hex_8f.hex_ff.Def_QuantumUC_Basic
import Definitions.hex_5b.hex_db.Def_QuantumUC_Network
import Definitions.hex_83.hex_a5.Def_QuantumUC_Complexity
import Definitions.hex_9f.hex_38.Def_QuantumUC_Security
import Definitions.hex_4f.hex_48.Def_QuantumUC_Program
import Definitions.hex_ad.hex_0d.Def_QuantumUC_Functionalities
import Definitions.hex_48.hex_f9.Def_QuantumUC_StandAlone

set_option autoImplicit false

noncomputable section
open Classical

namespace QuantumUC

/-- arXiv:0910.2912v1, **Theorem 20**, p. 21: let `π` be a protocol with parties Alice and Bob (no
ideal functionality) in which Alice takes no input and does not accept messages after sending her
output. If `π` implements the two-party functionality `F` in the statistical quantum stand-alone
model for corrupted Bob with a simulator that is quantum-polynomial-time, simulates the adversary
as a black box without rewinding and outputs the adversary's output (`Sim*`), then `π`
statistically quantum-UC-emulates `F` in the case of corrupted Bob. -/
theorem theorem_20 (A B : MachineOp) (F : Functionality)
    (hA : IsMachine A) (hB : IsMachine B) (hF : ∀ C : Set Str, IsMachine (F.op C))
    (hFid : F.id ≠ alice ∧ F.id ≠ bob ∧ F.id ≠ environment ∧ F.id ≠ adversary ∧ F.id ≠ advInt)
    (hnoinput : NoInput A) (hsilent : SilentAfterOutput A)
    (hsa : ∃ SimStar : MachineOp, IsMachine SimStar ∧ IsQPT SimStar ∧
      StandaloneSecureBobBB (twoParty A B) F SimStar) :
    StatEmulatesFor {bob} (twoParty A B) (idealProto (twoParty A B) F) := by sorry

end QuantumUC
