-- Prove2me | Theorems.hex_11.hex_2e.Thm_QuantumUC_theorem_18
-- name    : QuantumUC.theorem_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:21.27876+00:00
-- url     : https://prove2.me/theorems/112eb527-0fa5-5119-a181-770ccd74c565
-- title:
--   Theorem 18 — computational quantum lifting: QPPT classical-UC emulation implies computational quantum-UC emulation
-- statement:
--   Let $\pi$ and $\rho$ be classical protocols. If $\pi$ QPPT classical-UC-emulates $\rho$ (Definition 17), then $\pi$ computationally quantum-UC-emulates $\rho$ (Definition 4).
--
--   Differences from the source:
--   - encoding: Hilbert spaces C^N with N countable, density operators P(H), superoperators = completely positive trace-preserving maps (p. 10) → operators as coefficient arrays Matrix N N ℂ; densities = published IsDensity; superoperators = published IsTraceClassChannel (linear on trace class, every finite ampliation maps density operators to density operators); reason: same objects: complete positivity is n-positivity for every finite n, and a CPTP map on P(H) extends uniquely to a linear map on trace class; no finite-dimensional cutoff
--   - encoding: network = set of machines with pairwise distinct identities, H_N = H_class ⊗ H_quant ⊗ ⨂_{id ∈ ids_N} H_state_id (p. 11) → Network := Str → Option MachineOp (machine by identity); basis labels of H_N are (class, quant, local state of every identity); reason: identities without a machine are never activated, their registers stay ε, so the execution and Pr[Exec_N(k,z)=1] are the paper's
--   - reading: network execution (p. 11) does not say what happens on an unparsable H_class content or a message to an identity without machine; corruption party (p. 12) on an unparsable content → nobody is activated and the post-step check resets H_class to (ε, environment, ε), H_quant to ε; the corruption party writes ε; reason: the paper's own reset rule for ill-formed messages; these contents never occur in executions of well-formed machines
--   - encoding: keywords are fixed but arbitrary distinct non-empty words; (id_sender, id_rcpt, m) is a bitstring (pp. 9, 11) → keyword n is 1^{n+1}; tuples of bitstrings are encoded by the injective prefix-free code tup (each bit doubled, components terminated by 01); reason: every statement is invariant under renaming the keywords and under changing the injective message encoding
--   - reading: quantum-polynomial-time: a uniform sequence of quantum circuits C_k implements E^(k) (p. 11, footnote 6) → IsQPT: a published poly-time generator writes, on (1^k, 1^L), a circuit over a finite universal gate set (published IsUniversalGateSet) that, with the registers encoded into L+1 qubits each, implements E^(k) on every density operator supported on register contents of length ≤ L; reason: a circuit acts on finitely many qubits while the registers are unbounded; this is polynomial time in k and in the length of the register contents, which makes Adv_dummy (forwarding messages of any length) quantum-polynomial-time as the paper asserts (p. 15)
--   - encoding: machines have superoperators as transition operators; protocols are sets of machines without the identities environment, adversary (pp. 11-12) → MachineOp := ℕ → Superop with the predicate IsMachine (quantified for Adv, Sim, Z) and IsProtocol (a hypothesis on given protocols); reason: Lean keeps the data and the validity conditions separate; the quantifiers range over exactly the machines of the paper
--   - reading: Definition 16: M is QPPT if a QPT M̃ exists with N ∪ {M} and N ∪ {M̃} perfectly indistinguishable for any network N → IsQPPTAt id M: classical M, QPT machine M̃ with PerfIndist (N with M at id) (N with M̃ at id) for every network N of machines; adversaries/simulators at id = adversary, environments at id = environment; reason: a machine's identity is its position in the network; 'any network' ranges over networks of machines
-- source:
--   arXiv:0910.2912v1, Theorem 18, p. 19

import Mathlib
import Definitions.hex_8f.hex_ff.Def_QuantumUC_Basic
import Definitions.hex_5b.hex_db.Def_QuantumUC_Network
import Definitions.hex_83.hex_a5.Def_QuantumUC_Complexity
import Definitions.hex_9f.hex_38.Def_QuantumUC_Security

set_option autoImplicit false

noncomputable section
open Classical

namespace QuantumUC

/-- arXiv:0910.2912v1, **Theorem 18** (Quantum lifting theorem – computational), p. 19: let `π`
and `ρ` be classical protocols; if `π` QPPT classical-UC-emulates `ρ` (Definition 17), then `π`
computationally quantum-UC-emulates `ρ` (Definition 4). -/
theorem theorem_18 (π ρ : Protocol) (hπ : IsProtocol π) (hρ : IsProtocol ρ)
    (hπc : IsClassicalProtocol π) (hρc : IsClassicalProtocol ρ)
    (h : QPPTClassicalUCEmulates π ρ) : CompQuantumUCEmulates π ρ := by sorry

end QuantumUC
