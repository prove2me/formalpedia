-- Prove2me | Theorems.hex_00.hex_cd.Thm_WeldedTreeLB_lemma_4_2
-- name    : WeldedTreeLB.lemma_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:45.287696+00:00
-- url     : https://prove2.me/theorems/00cd6315-d8a7-54eb-abd3-3057f3cf77ce
-- title:
--   Lemma 4.2 — a q-query cwO state stays O(Δ_Q + qS²N^{−1/4})-close to H_{≤S}
-- statement:
--   There is an absolute constant $C>0$ such that for every reachable-validity bound $\nu_{\mathrm{perm}}$, every even $n\ge2$, every $q\ge1$, every $Q\ge6q+2$ (component permutation calls, initialization included) with $Q\le\tfrac12\min\{M,K_{\min}\}$, and every finite workspace and algorithm receiving the entrance label: with $d=n/2+1$, $S=2dq=(n+2)q$ and $\Delta_Q=\sigma_{\mathrm{perm}}(Q,M)+\sum_c\sigma_{\mathrm{perm}}(Q,K_c)+q\sqrt{K/(M-Q)}+q\sqrt{Q/(K_{\min}-Q)}$, the joint state $|\psi_q\rangle$ after $q$ queries to $\mathrm{cwO}$, from the database initialized with the root label, satisfies $\|(I_A\otimes\Pi^\perp_{\le S})|\psi_q\rangle\|\le C(\Delta_Q+qS^2/N^{1/4})$. (The quantity $\delta_S$ defined in the lemma does not enter its conclusion.)
--
--   Differences from the source:
--   - encoding: n even (N = 2^n) → Even n ∧ 2 ≤ n; reason: at n = 0 each root is its own leaf, so leaf colors and the welds are undefined; every even n ≥ 2 is covered
--   - encoding: a quantum algorithm with arbitrary workspace and operations between queries → a unit initial state of the query registers and a finite workspace W, and unitaries U_0, …, U_q on all registers (oracle acting as O ⊗ I_W); reason: the standard purified query model; intermediate measurements are deferred
--   - encoding: the algorithm receives the labels of specified vertices (p. 13) → the labels are written into s input label registers before U_0; reason: equivalent to any other way of handing the labels to the algorithm
--   - reading: ν_perm, "a nondecreasing bound on ‖(1 − Π̄)|ψ⟩‖ for normalized states reached after at most r ordinary permutation queries, with the next query prepared" (p. 9) → IsReachValidityBound nu: monotone in r, and ‖ψ − Π̄ψ‖ ≤ nu r L for every state run U cpO (init ⊗ |∅⟩) j with j ≤ r, over any workspace and encoding; reason: literal reading; a circuit using another register for its permutation queries is equivalent after register swaps absorbed in the unitaries
--   - reading: the lesser color on "the lower child" (p. 11) → the lesser color on the child (2a+1)_{d+1}, the greater on (2a)_{d+1}; reason: a picture convention; the other choice is the image under a tree symmetry preserving the ensemble
--   - encoding: |A,B⟩ normalized by ∑ w = 1 (eq. (65)), undefined when M(A,B) = ∅ → |A,B⟩ := 0 when M(A,B) = ∅; reason: the spans H_{≤t} are unchanged
--   - reading: |(A,B)| = |C(A,B)|, the number of vertices of the core forest (Definition 3.14) → the sum over length-n/2 prefixes p, on both sides, of #{u ∈ cl(A_p) : |u| ≥ min(|g_p|, n)}; reason: the minimal connected subtree of cl(A_p) containing a_p and the marks is exactly the set of prefixes extending a_p
--   - reading: "Q = O(q + 1) bound the number of component permutation calls, including initialization" → every natural Q ≥ 6q + 2; reason: "Q bounds the number of component permutation calls" read as Q at least the explicit call count of the paper's circuit (counted in Params); larger Q are allowed as in the source
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Lemma 4.2, p. 23

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_48.hex_7b.Def_WeldedTreeLB_CompPerm
import Definitions.hex_80.hex_74.Def_WeldedTreeLB_Injective
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
import Definitions.hex_0b.hex_55.Def_WeldedTreeLB_Params

namespace WeldedTreeLB

/-- **Lemma 4.2** (arXiv:2609.26712v1, Lemma 4.2, p. 23). There is an absolute constant `C` such
that for every reachable-validity bound `ν_perm` (`σ_perm` by (36)), every even `n ≥ 2`, every
`q ≥ 1`, every `Q ≥ 6q + 2` (the component call count, initialization included) with
`Q ≤ ½ min{M, K_min}`, and every algorithm that receives the entrance label: with
`S = (n + 2)q`, the joint state `|ψ_q⟩` after `q` queries to `cwO`, starting from the database
initialized with the root label, satisfies `‖(I_A ⊗ Π^⊥_{≤S})|ψ_q⟩‖ ≤ C (Δ_Q + q S²/N^{1/4})`. -/
theorem lemma_4_2 : ∃ C : ℝ, 0 < C ∧
    ∀ (nu : ℕ → ℕ → ℝ), IsReachValidityBound nu →
    ∀ (n : ℕ), Even n → 2 ≤ n → ∀ (q Q : ℕ), 1 ≤ q → lbCalls q ≤ Q →
      (Q : ℝ) ≤ min (bigM n : ℝ) (Kmin n : ℝ) / 2 →
      ∀ (W : Type) [Fintype W] [DecidableEq W] (A : WAlg n 1 W), A.IsValid →
        ‖onDb (1 - PiLe n ((n + 2) * q)) (cwState A (fun _ => root n false) q)‖ ≤
          C * (DeltaQ nu n q Q + q * (((n + 2) * q : ℕ) : ℝ) ^ 2 / quarterN n) := by sorry

end WeldedTreeLB
