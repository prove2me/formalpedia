-- Prove2me | Theorems.hex_19.hex_49.Thm_RedundancyFreeHam_lemma_5
-- name    : RedundancyFreeHam.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:02.798972+00:00
-- url     : https://prove2.me/theorems/1949d569-6718-5b3a-879d-7dd0edba870c
-- title:
--   Lemma 5 (corrected: kernel of $P_i+P_j$, not $P_iP_j$): spectrum of $h^{fk}_i+h^{fk}_j$
-- statement:
--   Fix the local dimension $D$. For every $\varepsilon>0$ there is $c>0$ such that, for every system as in Lemma 4, every $\beta\ge0$ with $\beta d\le c$ and all sites $i\ne j$:
--
--   1. $h^{fk}_i(\beta)+h^{fk}_j(\beta)$ has the same number of zero eigenvalues as $P_i+P_j$;
--   2. every nonzero eigenvalue of $h^{fk}_i(\beta)+h^{fk}_j(\beta)$ is at least $\Delta=1-\varepsilon$.
--
--   So the nonzero eigenvalues are bounded below by a quantity $\Delta$ that approaches 1 as $\beta d\to0$.
--
--   Differences from the source:
--   - correction: the same number of zero eigenvalues as P_iP_j does → the same number of zero eigenvalues as P_i + P_j; reason: the proof (p. 24) concludes 'it has the same number of zero eigenvalues as P_i + P_j does'; for commuting projectors on different sites ker(P_iP_j) = ker P_i + ker P_j is strictly larger than ker P_i ∩ ker P_j (any D ≥ 2), so the printed claim is false
--   - reading: for sufficiently small βd; Δ approaching 1 as βd → 0 → for every ε > 0 a threshold c depending only on D and ε, uniform in the system, i and j, with nonzero eigenvalues ≥ 1 − ε; reason: the uniform reading of 'sufficiently small'
--   - encoding: β ≥ 0 implicit → β ≥ 0 stated as a hypothesis; reason: the inverse temperature is nonnegative
--   - reading: a graph of degree at most G; H a sum of edge terms with ‖O_{i,j}‖ ≤ 1 → maximum degree at most d (FKAdmissible); Hermitian terms with ‖O_{i,j}‖ ≤ 1; reason: the printed G is the degree d used in every statement of Section VII; Hamiltonian terms are Hermitian
-- source:
--   arXiv:2610.03697v1, Lemma 5, p. 24 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Lemma 5, p. 24)

import Mathlib
import Definitions.hex_a8.hex_20.Def_RedundancyFreeHam_FeiguinKlich

namespace RedundancyFreeHam

/-- **Lemma 5** (corrected: kernel dimension of `P_i + P_j`, as the proof concludes, not of
`P_i P_j`; arXiv:2610.03697v1, p. 24). For `i ≠ j` and sufficiently small `βd`,
`h^fk_i(β) + h^fk_j(β)` has as many zero eigenvalues as `P_i + P_j`, and its nonzero eigenvalues are
at least `Δ`, with `Δ → 1` as `βd → 0`: for every `ε > 0` there is `c > 0` such that `βd ≤ c` gives
kernel dimension `dim ker(P_i + P_j)` and nonzero eigenvalues `≥ 1 − ε`. -/
theorem lemma_5 (D : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ (n d : ℕ) (G : SimpleGraph (Fin n))
        (O : Fin n → Fin n → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ),
        1 ≤ d → FKAdmissible G d O → ∀ β : ℝ, 0 ≤ β → β * d ≤ c →
      ∀ i j : Fin n, i ≠ j →
        kerDim (fkH G O β i + fkH G O β j) =
          kerDim (projME (n := n) (D := D) i + projME (n := n) (D := D) j) ∧
        ∀ μ ∈ spectrum ℂ (fkH G O β i + fkH G O β j), μ ≠ 0 → 1 - ε ≤ μ.re := by sorry

end RedundancyFreeHam
