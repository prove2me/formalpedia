-- Prove2me | Theorems.hex_47.hex_e2.Thm_WeldedTreeLB_corollary_3_5
-- name    : WeldedTreeLB.corollary_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:23.483166+00:00
-- url     : https://prove2.me/theorems/47e2b2a9-0a30-54b8-ae98-3401e80f2414
-- title:
--   Corollary 3.5 — sanitized simulation by cwO̅ (60)
-- statement:
--   There is an absolute constant $C>0$ such that, under the hypotheses of Lemma 3.4 and for every reachable-validity bound $\nu_{\mathrm{perm}}$ ($\sigma_{\mathrm{perm}}$ by (36)), with $\rho^{(\overline{\mathrm{cwO}})}_A$ the subnormalized final reduced state of the sanitized experiment (sanitized initialization, $\overline{\mathrm{cwO}}$ queries): $\tfrac12\|\rho^{(wO)}_A-\rho^{(\overline{\mathrm{cwO}})}_A\|_1\le\varepsilon_{\mathrm{perm}}(Q,M)+\sum_c\varepsilon_{\mathrm{perm}}(Q,K_c)+\sigma_{\mathrm{perm}}(Q,M)+\sum_c\sigma_{\mathrm{perm}}(Q,K_c)+C\,q\sqrt{K/(M-Q)}$.
--
--   Differences from the source:
--   - encoding: n even (N = 2^n) → Even n ∧ 2 ≤ n; reason: at n = 0 each root is its own leaf, so leaf colors and the welds are undefined; every even n ≥ 2 is covered
--   - encoding: a quantum algorithm with arbitrary workspace and operations between queries → a unit initial state of the query registers and a finite workspace W, and unitaries U_0, …, U_q on all registers (oracle acting as O ⊗ I_W); reason: the standard purified query model; intermediate measurements are deferred
--   - encoding: the algorithm receives the labels of specified vertices (p. 13) → the labels are written into s input label registers before U_0; reason: equivalent to any other way of handing the labels to the algorithm
--   - reading: ε_perm, "a uniform trace-distance soundness bound for q queries to a compressed permutation on a set of size L" (p. 9) → IsSoundnessBound eps: ½‖ρ^(perm) − ρ^(cpO)‖₁ ≤ eps q L for every L, encoding of [L], finite workspace, algorithm and q; reason: "uniform" read as uniform over algorithms, workspaces and encodings; the result is stated for every such eps
--   - reading: ν_perm, "a nondecreasing bound on ‖(1 − Π̄)|ψ⟩‖ for normalized states reached after at most r ordinary permutation queries, with the next query prepared" (p. 9) → IsReachValidityBound nu: monotone in r, and ‖ψ − Π̄ψ‖ ≤ nu r L for every state run U cpO (init ⊗ |∅⟩) j with j ≤ r, over any workspace and encoding; reason: literal reading; a circuit using another register for its permutation queries is equivalent after register swaps absorbed in the unitaries
--   - reading: the lesser color on "the lower child" (p. 11) → the lesser color on the child (2a+1)_{d+1}, the greater on (2a)_{d+1}; reason: a picture convention; the other choice is the image under a tree symmetry preserving the ensemble
--   - reading: "Q = O(q + s)" with the notation of Lemma 3.4 → every natural Q ≥ 6q + 2s; reason: "Q bounds the number of component permutation calls" read as Q at least the explicit call count of the paper's circuit (counted in Params); larger Q are allowed as in the source
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Corollary 3.5, p. 14

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_48.hex_7b.Def_WeldedTreeLB_CompPerm
import Definitions.hex_80.hex_74.Def_WeldedTreeLB_Injective
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
import Definitions.hex_0b.hex_55.Def_WeldedTreeLB_Params

namespace WeldedTreeLB

/-- **Corollary 3.5** (Sanitized simulation; arXiv:2609.26712v1, Corollary 3.5, p. 14, eq. (60)).
Under the hypotheses of Lemma 3.4, with a reachable-validity bound `ν_perm` (`σ_perm` by (36)) and
`ρ^{(cwO̅)}` the subnormalized reduced state of the sanitized experiment (sanitized
initialization): `½‖ρ^{(wO)} − ρ^{(cwO̅)}‖₁ ≤ ε_perm(Q, M) + ∑_c ε_perm(Q, K_c) + σ_perm(Q, M) +
∑_c σ_perm(Q, K_c) + C q √(K/(M − Q))`, `C` absolute. -/
theorem corollary_3_5 : ∃ C : ℝ, 0 < C ∧
    ∀ (eps nu : ℕ → ℕ → ℝ), IsSoundnessBound eps → IsReachValidityBound nu →
    ∀ (n : ℕ), Even n → 2 ≤ n → ∀ (s : ℕ) (vs : Fin s → Vert n) (q Q : ℕ),
      simCalls q s ≤ Q → Q < bigM n →
      ∀ (W : Type) [Fintype W] [DecidableEq W] (A : WAlg n s W), A.IsValid →
        (1 / 2 : ℝ) * traceNorm (wRho A vs q - reduced (cwObarState A vs q)) ≤
          eps Q (bigM n) + ∑ c : Color, eps Q (Kc n c) +
            sigmaPerm nu Q (bigM n) + ∑ c : Color, sigmaPerm nu Q (Kc n c) +
            C * q * Real.sqrt ((bigK n : ℝ) / ((bigM n : ℝ) - Q)) := by sorry

end WeldedTreeLB
