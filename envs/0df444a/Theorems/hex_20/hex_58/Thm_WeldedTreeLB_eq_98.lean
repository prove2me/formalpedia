-- Prove2me | Theorems.hex_20.hex_58.Thm_WeldedTreeLB_eq_98
-- name    : WeldedTreeLB.eq_98
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:42.733669+00:00
-- url     : https://prove2.me/theorems/205810cb-1c4e-58fb-ab85-6f7574790e16
-- title:
--   Eq. (98) — an output path forces a recorded path: p_path ≤ ‖Γ|ψ_q⟩‖² + O(E_Q + V_Q)
-- statement:
--   There is an absolute constant $C>0$ such that for every soundness bound $\varepsilon_{\mathrm{perm}}$, every even $n\ge2$, every $q\ge1$, every $Q\ge10(q+1)$ (component calls of the algorithm and the path verifier) with $Q\le\min\{M,K_{\min}\}/2$, and every finite workspace and algorithm receiving $P(\underline0_0)$: $p_{\mathrm{path}}\le\|\Gamma|\psi_q\rangle\|^2+C(E_Q+V_Q)$, where $|\psi_q\rangle$ is the ordinary compressed state of Lemma 4.2.
--
--   Differences from the source:
--   - encoding: n even (N = 2^n) → Even n ∧ 2 ≤ n; reason: at n = 0 each root is its own leaf, so leaf colors and the welds are undefined; every even n ≥ 2 is covered
--   - encoding: a quantum algorithm with arbitrary workspace and operations between queries → a unit initial state of the query registers and a finite workspace W, and unitaries U_0, …, U_q on all registers (oracle acting as O ⊗ I_W); reason: the standard purified query model; intermediate measurements are deferred
--   - encoding: the algorithm outputs a finite label sequence → the output is a decoding of a final computational-basis measurement of all registers into a list of labels; reason: any final measurement is a unitary (absorbed in U_q, with ancillas in W) followed by a basis measurement
--   - encoding: the algorithm receives the labels of specified vertices (p. 13) → the labels are written into s input label registers before U_0; reason: equivalent to any other way of handing the labels to the algorithm
--   - reading: ε_perm, "a uniform trace-distance soundness bound for q queries to a compressed permutation on a set of size L" (p. 9) → IsSoundnessBound eps: ½‖ρ^(perm) − ρ^(cpO)‖₁ ≤ eps q L for every L, encoding of [L], finite workspace, algorithm and q; reason: "uniform" read as uniform over algorithms, workspaces and encodings; the result is stated for every such eps
--   - reading: the lesser color on "the lower child" (p. 11) → the lesser color on the child (2a+1)_{d+1}, the greater on (2a)_{d+1}; reason: a picture convention; the other choice is the image under a tree symmetry preserving the ensemble
--   - generalization: outputs "an ordered sequence of labels forming a path" from P(0̲_0) to P(0̄_0) → accepted outputs: first label P(0̲_0), last label P(0̄_0), consecutive labels joined by an edge of T_{P,W}; walks (repeated labels) are accepted; reason: a larger success event makes the upper bound stronger; the source proof erases loops first
--   - reading: "Q = O(q + 1) a sufficiently large bound on component queries" (algorithm and the verifier's O(q + 1) calls) → every natural Q ≥ 10(q + 1); reason: "Q bounds the number of component permutation calls" read as Q at least the explicit call count of the paper's circuit (counted in Params); larger Q are allowed as in the source
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Eq. (98) (proof of Theorem 4.3), p. 26

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_48.hex_7b.Def_WeldedTreeLB_CompPerm
import Definitions.hex_80.hex_74.Def_WeldedTreeLB_Injective
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
import Definitions.hex_0b.hex_55.Def_WeldedTreeLB_Params

namespace WeldedTreeLB

/-- **Eq. (98)** (From an output path to a recorded path; arXiv:2609.26712v1, proof of
Theorem 4.3, p. 26). There is an absolute constant `C` such that for every soundness bound
`ε_perm`, every even `n ≥ 2`, every `q ≥ 1`, every `Q ≥ 10(q + 1)` (the component call count of the
algorithm and the path verifier) with `Q ≤ min{M, K_min}/2`, and every algorithm that receives
the entrance label, with `|ψ_q⟩` the ordinary compressed state of Lemma 4.2:
`p_path ≤ ‖Γ|ψ_q⟩‖² + C (E_Q + V_Q)`. -/
theorem eq_98 : ∃ C : ℝ, 0 < C ∧
    ∀ (eps : ℕ → ℕ → ℝ), IsSoundnessBound eps →
    ∀ (n : ℕ), Even n → 2 ≤ n → ∀ (q Q : ℕ), 1 ≤ q → pathCalls q ≤ Q →
      (Q : ℝ) ≤ min (bigM n : ℝ) (Kmin n : ℝ) / 2 →
      ∀ (W : Type) [Fintype W] [DecidableEq W] (A : WAlg n 1 W), A.IsValid →
        pPath A q ≤ ‖onDb (Gamma n) (cwState A (fun _ => root n false) q)‖ ^ 2 +
          C * (EQ eps n Q + VQ n Q) := by sorry

end WeldedTreeLB
