-- Prove2me | Theorems.hex_1f.hex_d6.Thm_UFThreshold_theorem_8
-- name    : UFThreshold.theorem_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T10:10:05.258091+00:00
-- url     : https://prove2.me/theorems/1fd69722-b9d1-562e-8c90-ea1d40cbf1be
-- title:
--   Theorem 8 — spacetime locality of the detector graph, witnessed by the S1 circuit (corrected: detector indexing, final-readout detectors)
-- statement:
--   There is a constant $C>0$, independent of the code distance, such that for every $d\ge3$ the syndrome extraction circuit of Supplementary Information S1 for the $[[d^2,1,d]]$ rotated surface code has the following properties.
--
--   1. It is a syndrome extraction circuit (Definition 1): in each round the measured observable of the measurement qubit of every face $f$, conjugated back through the CNOT steps, equals $s_f$ times the stabilizer of the qubit's reset state, so the round measures $s_f$.
--   2. Every single pure-$X$ or pure-$Z$ fault flips at most two detectors (the premise of Definition 2).
--   3. In the $X$-error and in the $Z$-error detector graph, whenever two detectors $\hat m_{f,i}$ and $\hat m_{f',i'}$ are joined by an edge,
--
--   $$
--   \sqrt{|\vec r_f-\vec r_{f'}|^2+|i-i'|^2}\le C. \tag{17}
--   $$
--
--   Spacetime locality gives the polynomial growth of balls in the detector graph (Lemma S1) on which the error-clustering argument rests.
--
--   **Formalization Note** The paper states $C=\sqrt3$ for this circuit (p. 16). A Pauli-frame simulation of the circuit as formalized ($d=3,4,5,7$) finds detector-detector edges of length $\sqrt5$: a hook error, an $X$ error on an $X$-face measurement qubit after two of its CNOTs, flips two $Z$ faces two units apart. The theorem asserts only the existence of $C$.
--
--   Differences from the source:
--   - generalization: the code 'has a syndrome extraction circuit' whose detector graph is local → the S1 circuit itself satisfies Definition 1, Definition 2's premise and (17), for every d ≥ 3; reason: the S1 circuit is the paper's witness (p. 7, Supplementary S1); the existential statement follows
--   - reading: Definition 1: the circuit 'implements a projective measurement of s_f' → Heisenberg form: the measured ancilla Pauli conjugated back through the four CNOT steps equals the ancilla reset stabilizer times s_f (Paulis up to phase); reason: for stabilizer circuits this is what implementing the measurement of s_f means
--   - reading: Definition 2: 'any X or Z error in a faulty location flips one or two detectors' → every single pure-X or pure-Z fault flips at most two detectors; reason: some single faults flip none (an X error right after a |+⟩ reset), so 'one or two' can only mean 'at most two'
--   - reading: 'its detector graph' → both the X-error and the Z-error detector graphs, with one boundary vertex per detector; reason: the paper defines detector graphs for X and Z errors (p. 3)
--   - correction: detectors (S12): m̂_{f,i} := m_{f,0} if i = 0, m_{f,i−1} + m_{f,i} if i > 0, i ∈ [d] = {1,…,d}; no detector from the final readout → first-round detector m̂_{f,1} = m_{f,1}, and for every Z face a final-readout detector (parity of the face's final data outcomes) ⊕ m_{f,d}; reason: index typo (i ∈ [d] never equals 0); the memory experiment measures all data qubits at the end (p. 2), and without the final detectors a single data X error after round d flips the logical outcome undetected, so p_L ≥ Ω(p)
--   - encoding: data qubits (x, y) ∈ {1,…,d}^2, faces (S2) for odd d → data qubits {0,…,d−1}^2, faces by the rotated rule (corner (x,y) ∈ {−1,…,d−1}^2, X iff x+y odd), all d; reason: (S2) and (S5) use 0-based coordinates (digons D_y(0,2i), r_f = (−1/2, 2i+1/2)); for odd d the rule gives exactly (S2)-(S4), and the paper extends all arguments to even d (p. 15)
-- source:
--   Yoshida, Lake, Yamasaki, Proof of a finite threshold for the union-find decoder, arXiv:2602.20238v2, Theorem 8, p. 7

import Mathlib
import Definitions.hex_63.hex_b3.Def_UFThreshold_DetectorGraph

namespace UFThreshold

/-- Theorem 8 (arXiv:2602.20238v2, p. 7), witnessed by the circuit of Supplementary
Information S1: there is a constant `C > 0`, independent of `d`, such that for every `d ≥ 3` the
S1 circuit implements the stabilizer measurements (Definition 1), every single pure-`X` or pure-`Z`
fault flips at most two detectors (Definition 2's premise), and every edge between two detectors
`m̂_{f,i}`, `m̂_{f',i'}` of the `X`- or `Z`-error detector graph has
`√(|r_f - r_{f'}|² + |i - i'|²) ≤ C` (17). -/
theorem theorem_8 :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 3 ≤ d →
      IsSyndromeExtraction d ∧
      ∀ τ : ErrType, IsGraphlike d τ ∧
        ∀ u v : Det d τ, (detGraph d τ).Adj (Sum.inl u) (Sum.inl v) → spacetimeDist u v ≤ C := by sorry

end UFThreshold
