-- Prove2me | Theorems.hex_1e.hex_75.Thm_PerfCompQPS_lemma_2_5
-- name    : PerfCompQPS.lemma_2_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:36:25.957785+00:00
-- url     : https://prove2.me/theorems/1e75dfa7-835d-5c8b-93ed-8340c71cb29e
-- title:
--   Lemma 2.5 (single-qubit exact-half calibration): (2/3, 1/3) → completeness exactly 1/2, soundness 1/3, same number of messages
-- statement:
--   For every admissible gate set $G$ there is a transformation $V\mapsto V'$ of interactive verifiers, computed by a polynomial-time map on codes, such that for every verifier $V$ with $m=2\ell\ge2$ messages: $V'$ has $m$ messages; if some prover is accepted by $V$ with probability $\ge2/3$, then some prover is accepted by $V'$ with probability exactly $1/2$; and if every prover is accepted by $V$ with probability $\le1/3$, then every prover is accepted by $V'$ with probability $\le1/3$.
--
--   Differences from the source:
--   - reading: completeness exactly 1/2 → some prover is accepted by V′ with probability exactly 1/2 (no claim that the maximum is 1/2); reason: the proof constructs that prover, and Lemma 2.6 uses exactly that prover; the maximum can exceed 1/2 (a prover sending |1⟩ in A)
--   - reading: an explicit transformation of proof systems → a polynomial-time computable map on verifier codes (T (code V) = code (f V)), uniform in V; reason: "explicit" is what Theorem 1.1 applies to the polynomial-time generated verifiers V_x; a map chosen separately for each instance would make the lemma trivial
--   - reading: m even → m = 2ℓ with ℓ ≥ 1; reason: footnote 2 (p. 3): the transformation applies to systems with at least two messages, the last sent by the prover; with ℓ = 0 there is no prover message to extend
--   - encoding: completeness/soundness of a proof system for a promise problem → the clauses for one verifier V (one input), quantified over every V; reason: the promise-problem form follows by applying the clause at every x ∈ I_yes ∪ I_no
--   - reading: "any reasonable gateset" (p. 3) → every gate set G with IsAdmissibleGateSet G (H, X, CNOT exactly implementable; every gate's inverse and controlled version exactly implementable, with ancillas); reason: the paper does not define "reasonable"; these are the exact operations its constructions use (EPR pairs and projections, coherent copies, controlled V_j and V_j†); stated for every such G
--   - encoding: message and private registers whose sizes may change along the interaction (footnote 11); intermediate verifier measurements (Protocol 1, step 2.2) → one fixed-width register (M, W) padded with |0⟩ qubits; unitary verifier circuits and one final measurement of an output wire; reason: padding is the paper's own footnote 12, and deferring measurements to the end is standard; the classes and the acceptance probabilities are unchanged
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Lemma 2.5, p. 11

import Definitions.hex_81.hex_a8.Def_PerfCompQPS_Interactive
import Definitions.hex_df.hex_92.Def_PerfCompQPS_Constants

open Matrix

namespace PerfCompQPS

open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PolyTimeComputable)

/-- Lemma 2.5 (p. 11), single-qubit exact-half calibration. A polynomial-time map on codes takes every
verifier `V` with `m = 2ℓ ≥ 2` messages to a verifier `f V` with `m` messages such that, on every
input, completeness at least `2/3` gives a prover accepted with probability exactly `1/2`, and
soundness at most `1/3` is kept. -/
theorem lemma_2_5 (G : GateSet) (hG : IsAdmissibleGateSet G) :
    ∃ (T : Str → Str) (f : IPVerifier G → IPVerifier G),
      PolyTimeComputable T ∧ (∀ V, T V.encode = (f V).encode) ∧
      ∀ V : IPVerifier G, 1 ≤ V.rounds →
        (f V).rounds = V.rounds ∧
        (V.AcceptsWith (2 / 3) → (f V).AcceptsExactly (1 / 2)) ∧
        (V.AcceptsAllAtMost (1 / 3) → (f V).AcceptsAllAtMost (1 / 3)) := by sorry

end PerfCompQPS
