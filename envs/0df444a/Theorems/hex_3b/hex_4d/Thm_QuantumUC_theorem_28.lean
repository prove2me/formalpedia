-- Prove2me | Theorems.hex_3b.hex_4d.Thm_QuantumUC_theorem_28
-- name    : QuantumUC.theorem_28
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:46.048527+00:00
-- url     : https://prove2.me/theorems/3b4dcb7d-8346-5a1d-ba96-523fbd3ab16b
-- title:
--   Theorem 28 — every classical PPT functionality with the footnote-12 interface has an $F_{COM}$-hybrid protocol that statistically quantum-UC-emulates it (corrected: honest outputs guaranteed)
-- statement:
--   Let $P$ be a finite set of party identities (not depending on the security parameter) and $F$ a classical probabilistic-polynomial-time functionality for the parties $P$ with the interface of footnote 12: $F$ = `ipsFunc P idF (fun _ => core)` for a reactive randomized core, the adversary being told the length of every input and of every output and scheduling every output; when no party is corrupted, every party can also fetch its queued outputs. Then there is a protocol $\pi$ with $parties_\pi=P$ in the $F_{COM}$-hybrid model (its other machines are instances of $F_{COM}$ between parties) that statistically quantum-UC-emulates $F$.
--
--   Differences from the source:
--   - encoding: Hilbert spaces C^N with N countable, density operators P(H), superoperators = completely positive trace-preserving maps (p. 10) → operators as coefficient arrays Matrix N N ℂ; densities = published IsDensity; superoperators = published IsTraceClassChannel (linear on trace class, every finite ampliation maps density operators to density operators); reason: same objects: complete positivity is n-positivity for every finite n, and a CPTP map on P(H) extends uniquely to a linear map on trace class; no finite-dimensional cutoff
--   - encoding: network = set of machines with pairwise distinct identities, H_N = H_class ⊗ H_quant ⊗ ⨂_{id ∈ ids_N} H_state_id (p. 11) → Network := Str → Option MachineOp (machine by identity); basis labels of H_N are (class, quant, local state of every identity); reason: identities without a machine are never activated, their registers stay ε, so the execution and Pr[Exec_N(k,z)=1] are the paper's
--   - reading: network execution (p. 11) does not say what happens on an unparsable H_class content or a message to an identity without machine; corruption party (p. 12) on an unparsable content → nobody is activated and the post-step check resets H_class to (ε, environment, ε), H_quant to ε; the corruption party writes ε; reason: the paper's own reset rule for ill-formed messages; these contents never occur in executions of well-formed machines
--   - encoding: keywords are fixed but arbitrary distinct non-empty words; (id_sender, id_rcpt, m) is a bitstring (pp. 9, 11) → keyword n is 1^{n+1}; tuples of bitstrings are encoded by the injective prefix-free code tup (each bit doubled, components terminated by 01); reason: every statement is invariant under renaming the keywords and under changing the injective message encoding
--   - reading: quantum-polynomial-time: a uniform sequence of quantum circuits C_k implements E^(k) (p. 11, footnote 6) → IsQPT: a published poly-time generator writes, on (1^k, 1^L), a circuit over a finite universal gate set (published IsUniversalGateSet) that, with the registers encoded into L+1 qubits each, implements E^(k) on every density operator supported on register contents of length ≤ L; reason: a circuit acts on finitely many qubits while the registers are unbounded; this is polynomial time in k and in the length of the register contents, which makes Adv_dummy (forwarding messages of any length) quantum-polynomial-time as the paper asserts (p. 15)
--   - encoding: machines have superoperators as transition operators; protocols are sets of machines without the identities environment, adversary (pp. 11-12) → MachineOp := ℕ → Superop with the predicate IsMachine (quantified for Adv, Sim, Z) and IsProtocol (a hypothesis on given protocols); reason: Lean keeps the data and the validity conditions separate; the quantifiers range over exactly the machines of the paper
--   - reading: probabilistic-polynomial-time classical machine (Definition 14, not defined in the paper) → IsPPT: the transition is the classical superoperator of the randomized function computed by a polynomial-time Mathlib multi-stack machine (published PolyTimeComputable) from (1^k, state, class, quant, coins) with a polynomial number of uniform coins (polynomial in k plus the register length); reason: the standard notion with the same length convention as IsQPT
--   - reading: dummy-party (Definition 5) on a message that is neither (environment, id_P, m) nor (id_F, id_P, m) → sends nothing (ε); reason: Definition 5 does not cover it; sending nothing returns control to the environment, as in the dummy-adversary's absence
--   - reading: 'a classical probabilistic-polynomial-time functionality' subject to footnote 12 → F = ipsFunc P idF (fun _ => core) with IsPPT (ipsWrap P idF core); core an arbitrary reactive randomized function of (state, sender, input), classical by construction; F does not depend on the corruption set; reason: footnote 12 is part of the hypothesis; a machine of the model cannot observe corruption
--   - reading: 'Assuming the number of protocol parties does not depend on the security parameter'; ρ_F = {P̃ : P ∈ parties_π} ∪ {F} → P : Finset Str fixed; the protocol has parties_π = P; reason: Definition 6 builds the dummy parties from parties_π, so they must be F's parties
--   - reading: 'a protocol π in the F_COM-hybrid model' → InComHybrid π: every non-party machine is an instance F_COM^{X→Y,ℓ'} between parties of π (any number, directions and lengths ℓ'); reason: p. 15: σ^F is a protocol in the F-hybrid model
--   - correction: footnote 12: the adversary 'may decide when this output is to be scheduled', also when no party is corrupted → with no corrupted party every party can moreover fetch its queued outputs from F (ipsWrapFetch); for every nonempty corruption set F is the bare footnote-12 interface (ipsWrap); reason: with the bare interface the protocol whose parties never act emulates every such F (the simulator never delivers an output), so the printed theorem has a trivial witness and says nothing; the paper's protocol (IPS08 with π_QOT) delivers the outputs in honest executions, and without this condition Theorem 31, which the paper states as the contrast to this theorem, is false (DISPROOF.md §4); standard non-triviality (CLOS02). Excluded cases: none (the hypothesis on F is unchanged; the conclusion is stronger)
-- source:
--   arXiv:0910.2912v1, Theorem 28, p. 27

import Mathlib
import Definitions.hex_8f.hex_ff.Def_QuantumUC_Basic
import Definitions.hex_5b.hex_db.Def_QuantumUC_Network
import Definitions.hex_83.hex_a5.Def_QuantumUC_Complexity
import Definitions.hex_9f.hex_38.Def_QuantumUC_Security
import Definitions.hex_4f.hex_48.Def_QuantumUC_Program
import Definitions.hex_ad.hex_0d.Def_QuantumUC_Functionalities

set_option autoImplicit false

noncomputable section
open Classical

namespace QuantumUC

/-- arXiv:0910.2912v1, **Theorem 28**, p. 27: let `F` be a classical probabilistic-polynomial-time
functionality with the interface of footnote 12 (the adversary learns the length of every input and
of every output and schedules the outputs; with no corrupted party the outputs are guaranteed,
`ipsFunc`), for a set of parties `P` that does not depend on the security parameter. Then there exists a protocol `π` in the `F_COM`-hybrid model that statistically
quantum-UC-emulates `F`. -/
theorem theorem_28 (P : Finset Str) (idF : Str) (core : FuncCore)
    (hP : environment ∉ P ∧ adversary ∉ P ∧ idF ∉ P)
    (hidF : idF ≠ environment ∧ idF ≠ adversary)
    (hPPT : IsPPT (ipsWrap ↑P idF core)) :
    ∃ π : Protocol, IsProtocol π ∧ π.parties = ↑P ∧ InComHybrid π ∧
      StatQuantumUCEmulatesF π (ipsFunc ↑P idF (fun _ => core)) := by sorry

end QuantumUC
