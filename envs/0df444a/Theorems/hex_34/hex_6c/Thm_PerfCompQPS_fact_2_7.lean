-- Prove2me | Theorems.hex_34.hex_6c.Thm_PerfCompQPS_fact_2_7
-- name    : PerfCompQPS.fact_2_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:09.91911+00:00
-- url     : https://prove2.me/theorems/346c0501-946e-54f0-9938-1a07c7831f17
-- title:
--   Fact 2.7 (efficiently preparable terminal state): the honest terminal state of the Lemma 2.6 system on (Z, Z′) is exactly |Φ⁺⟩
-- statement:
--   For every admissible gate set $G$, the EPR-pair completion $V\mapsto V'$ of Lemma 2.6 (polynomial-time on codes, $m+2$ messages, soundness $g_{\mathrm{EPR}}(s)$ for $s<1/2$) can be chosen together with two distinct wires $\mathsf Z,\mathsf Z'$ of $V'$ and a preparation circuit $C_V$ computed in polynomial time from the code of $V$, such that $C_V$ prepares a state accepted with certainty by $V'$, and, whenever some prover is accepted by $V$ with probability exactly $1/2$, some prover of $V'$ with a unit private state $|\chi\rangle$ has
--   - pre-final state (after its last action, before the verifier's final circuit, which performs the projection onto $|\Phi^+\rangle$) equal to $|\Phi^+\rangle_{\mathsf{ZZ'}}\otimes|\bar0\rangle\otimes|\chi\rangle$: the terminal state on $(\mathsf Z,\mathsf Z')$ is exactly the EPR pair;
--   - terminal state equal to $C_V|\bar0\rangle\otimes|\chi\rangle$: it is efficiently preparable.
--
--   Differences from the source:
--   - generalization: the terminal state on (Z, Z′) for yes instances is exactly |Φ⁺⟩ → the whole state of (M, W) before the final circuit is |Φ⁺⟩_{ZZ′} ⊗ |0̄⟩, in product with the prover's private state; reason: its reduced state on (Z, Z′) is |Φ⁺⟩⟨Φ⁺|, the paper's claim; the honest prover of the proof can return the other message qubits as |0⟩
--   - reading: "efficiently preparable" → the terminal state before the final measurement is C_V|0̄⟩ ⊗ |χ⟩ for a preparation circuit C_V computed in polynomial time from the code of V and accepted with certainty; reason: this is the hypothesis Theorem 3.1 needs (p. 15: "both the initial state and the terminal state are efficiently preparable")
--   - encoding: "the resulting proof system underlying Lemma 2.6" → an existential transformation that also satisfies the message count and soundness clauses of Lemma 2.6; reason: Lemma 2.6 is existential; restating its clauses identifies the system the fact is about
--   - reading: "any reasonable gateset" (p. 3) → every gate set G with IsAdmissibleGateSet G (H, X, CNOT exactly implementable; every gate's inverse and controlled version exactly implementable, with ancillas); reason: the paper does not define "reasonable"; these are the exact operations its constructions use (EPR pairs and projections, coherent copies, controlled V_j and V_j†); stated for every such G
--   - encoding: message and private registers whose sizes may change along the interaction (footnote 11); intermediate verifier measurements (Protocol 1, step 2.2) → one fixed-width register (M, W) padded with |0⟩ qubits; unitary verifier circuits and one final measurement of an output wire; reason: padding is the paper's own footnote 12, and deferring measurements to the end is standard; the classes and the acceptance probabilities are unchanged
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Fact 2.7, p. 12

import Definitions.hex_81.hex_a8.Def_PerfCompQPS_Interactive
import Definitions.hex_df.hex_92.Def_PerfCompQPS_Constants

open Matrix

namespace PerfCompQPS

open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PolyTimeComputable)

/-- Fact 2.7 (p. 12). The EPR-pair completion of Lemma 2.6 (same message count and soundness clause)
can be chosen with two designated wires `Z ≠ Z'` such that, on yes inputs (some prover accepted by
`V` with probability exactly `1/2`), an honest prover leaves the state `|Φ⁺⟩_{ZZ'} ⊗ |0̄⟩` on
`(M, W)`, tensored with a private state, just before the final verifier circuit, and the terminal
state before the final measurement is the state prepared by a circuit that is computed in polynomial
time from the code of `V` and accepted with certainty by the final measurement. -/
theorem fact_2_7 (G : GateSet) (hG : IsAdmissibleGateSet G) :
    ∃ (T : Str → Str) (f : IPVerifier G → IPVerifier G) (Tp : Str → Str)
      (prep : (V : IPVerifier G) → PrepCircuit G ((f V).msgQubits + (f V).privQubits))
      (zZ zZ' : (V : IPVerifier G) → Fin ((f V).msgQubits + (f V).privQubits)),
      PolyTimeComputable T ∧ (∀ V, T V.encode = (f V).encode) ∧
      PolyTimeComputable Tp ∧ (∀ V, Tp V.encode = (prep V).encode) ∧
      ∀ V : IPVerifier G,
        (f V).rounds = V.rounds + 1 ∧
        (∀ s : ℝ, s < 1 / 2 → V.AcceptsAllAtMost s → (f V).AcceptsAllAtMost (gEPR s)) ∧
        zZ V ≠ zZ' V ∧
        (f V).PrepAcceptedWithCertainty (prep V) ∧
        (V.AcceptsExactly (1 / 2) →
          ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (pr : Prover (f V) P) (χ : P → ℂ),
            ∑ q, ‖χ q‖ ^ 2 = 1 ∧
            pr.preFinalState = (fun a => eprVec (zZ V) (zZ' V) a.1 * χ a.2) ∧
            pr.terminalState = (fun a => (prep V).prepared a.1 * χ a.2)) := by sorry

end PerfCompQPS
