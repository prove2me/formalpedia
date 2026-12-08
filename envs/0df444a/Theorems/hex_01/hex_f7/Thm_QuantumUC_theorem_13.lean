-- Prove2me | Theorems.hex_01.hex_f7.Thm_QuantumUC_theorem_13
-- name    : QuantumUC.theorem_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:45.910482+00:00
-- url     : https://prove2.me/theorems/01f76def-963d-5d16-89ed-0740eb612f80
-- title:
--   Theorem 13 — universal composition: $\pi$ emulates $\rho$ implies $\sigma^\pi$ emulates $\sigma^\rho$, statistical and computational
-- statement:
--   Let $\pi,\rho,\sigma$ be quantum-polynomial-time protocols (every machine QPT), $p$ a polynomial bounding the number of instances $\sigma$ invokes, and `caller` an efficiently computable assignment of a calling machine of $\sigma$ to each machine of each instance. If $\pi$ statistically quantum-UC-emulates $\rho$, then $\sigma^\pi$ statistically quantum-UC-emulates $\sigma^\rho$; if $\pi$ computationally quantum-UC-emulates $\rho$, then $\sigma^\pi$ computationally quantum-UC-emulates $\sigma^\rho$.
--
--   Differences from the source:
--   - encoding: Hilbert spaces C^N with N countable, density operators P(H), superoperators = completely positive trace-preserving maps (p. 10) → operators as coefficient arrays Matrix N N ℂ; densities = published IsDensity; superoperators = published IsTraceClassChannel (linear on trace class, every finite ampliation maps density operators to density operators); reason: same objects: complete positivity is n-positivity for every finite n, and a CPTP map on P(H) extends uniquely to a linear map on trace class; no finite-dimensional cutoff
--   - encoding: network = set of machines with pairwise distinct identities, H_N = H_class ⊗ H_quant ⊗ ⨂_{id ∈ ids_N} H_state_id (p. 11) → Network := Str → Option MachineOp (machine by identity); basis labels of H_N are (class, quant, local state of every identity); reason: identities without a machine are never activated, their registers stay ε, so the execution and Pr[Exec_N(k,z)=1] are the paper's
--   - reading: network execution (p. 11) does not say what happens on an unparsable H_class content or a message to an identity without machine; corruption party (p. 12) on an unparsable content → nobody is activated and the post-step check resets H_class to (ε, environment, ε), H_quant to ε; the corruption party writes ε; reason: the paper's own reset rule for ill-formed messages; these contents never occur in executions of well-formed machines
--   - encoding: keywords are fixed but arbitrary distinct non-empty words; (id_sender, id_rcpt, m) is a bitstring (pp. 9, 11) → keyword n is 1^{n+1}; tuples of bitstrings are encoded by the injective prefix-free code tup (each bit doubled, components terminated by 01); reason: every statement is invariant under renaming the keywords and under changing the injective message encoding
--   - reading: quantum-polynomial-time: a uniform sequence of quantum circuits C_k implements E^(k) (p. 11, footnote 6) → IsQPT: a published poly-time generator writes, on (1^k, 1^L), a circuit over a finite universal gate set (published IsUniversalGateSet) that, with the registers encoded into L+1 qubits each, implements E^(k) on every density operator supported on register contents of length ≤ L; reason: a circuit acts on finitely many qubits while the registers are unbounded; this is polynomial time in k and in the length of the register contents, which makes Adv_dummy (forwarding messages of any length) quantum-polynomial-time as the paper asserts (p. 15)
--   - encoding: machines have superoperators as transition operators; protocols are sets of machines without the identities environment, adversary (pp. 11-12) → MachineOp := ℕ → Superop with the predicate IsMachine (quantified for Adv, Sim, Z) and IsProtocol (a hypothesis on given protocols); reason: Lean keeps the data and the validity conditions separate; the quantifiers range over exactly the machines of the paper
--   - reading: σ^π: σ invokes (up to polynomially many) instances of π, plays their environment, Z talks only to σ (Section 2.3, prose) → compose σ π p caller: instances j < p(k) with tagged identities inst j a; the caller `caller j a` (none, or an identity that is not environment, adversary or an instance identity; the map computable in polynomial time) is the environment of the machine a of instance j; messages to instance machines from other senders are ignored; parties_{σ^π} = parties_σ ∪ tagged parties of π; the theorem holds for every polynomial p and every such caller map; reason: the paper gives no formal definition; the bound p is σ's polynomial (the proof: 'σ invokes at most a polynomial number n of instances'); the caller map lets any machine of σ take any role of an instance (Theorem 28 composes OT instances between arbitrary pairs of parties; the role matching caller j a = some a is one instance); its efficient computability is part of σ invoking the instances (the environment Z_σ,i of the proof runs σ and the other instances)
-- source:
--   arXiv:0910.2912v1, Theorem 13, p. 15

import Mathlib
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_8f.hex_ff.Def_QuantumUC_Basic
import Definitions.hex_5b.hex_db.Def_QuantumUC_Network
import Definitions.hex_83.hex_a5.Def_QuantumUC_Complexity
import Definitions.hex_9f.hex_38.Def_QuantumUC_Security
import Definitions.hex_4f.hex_48.Def_QuantumUC_Program
import Definitions.hex_2d.hex_92.Def_QuantumUC_Compose

set_option autoImplicit false

noncomputable section
open Classical

namespace QuantumUC

open QAlgorithms.Complexity (PolyTimeComputable)

/-- arXiv:0910.2912v1, **Theorem 13** (Universal Composition Theorem), p. 15: for
quantum-polynomial-time protocols `π, ρ, σ`, if `π` quantum-UC-emulates `ρ` then `σ^π`
quantum-UC-emulates `σ^ρ`; both for statistical and computational quantum-UC-security. `σ^π` is
`compose σ π p caller` (Section 2.3), `σ` invoking at most `p(k)` instances, for every polynomial
`p` and every polynomial-time computable assignment `caller` of a caller (the machine of `σ` that
gives the inputs and gets the outputs; never `environment`, `adversary` or an instance identity) to
the machine `a` of instance `j`. -/
theorem theorem_13 (π ρ σ : Protocol) (p : Polynomial ℕ) (caller : ℕ → Str → Option Str)
    (hπ : IsProtocol π) (hρ : IsProtocol ρ) (hσ : IsProtocol σ)
    (hπq : IsQPTProtocol π) (hρq : IsQPTProtocol ρ) (hσq : IsQPTProtocol σ)
    (hcaller : ∀ (j : ℕ) (a c : Str), caller j a = some c →
      c ≠ environment ∧ c ≠ adversary ∧ parseInst c = none)
    (hcallerPoly : ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ (j : ℕ) (a : Str),
      g (tup [natStr j, a]) = (match caller j a with | some c => true :: c | none => [])) :
    (StatQuantumUCEmulates π ρ → StatQuantumUCEmulates (compose σ π p caller) (compose σ ρ p caller)) ∧
    (CompQuantumUCEmulates π ρ → CompQuantumUCEmulates (compose σ π p caller) (compose σ ρ p caller)) := by sorry

end QuantumUC
