-- Prove2me | Theorems.hex_15.hex_43.Thm_RedundancyFreeHam_theorem_2
-- name    : RedundancyFreeHam.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:43.406368+00:00
-- url     : https://prove2.me/theorems/1543ff39-e934-5552-87b3-ba7e8127b2d9
-- title:
--   Theorem 2: factor-two approximation of $Z_{n,G}$ at $\beta=\Theta(d^{-1/2})$ is NP-hard
-- statement:
--   There are positive integers $t\le b$ and $n_0$, and constants $0<c_1\le c_2$, with the following property. Fix any power of four $n=4^s\ge n_0$ and set $\beta=b/\sqrt n$, $\tilde J=t/b$. Then:
--
--   1. for every admissible rule choosing, for each graph, the field elements and the edge orientation of $H_G$, approximating $Z_{n,G}(\beta)$ within a factor of two on cubic graphs is NP-hard: the promise problem with YES instances $Z_{n,G}\ge4q$ and NO instances $Z_{n,G}<q$ (input: a cubic graph $G$ and a positive rational $q$) is NP-hard under polynomial-time many-one reductions;
--   2. for every nonempty cubic graph $G$, the Hamiltonian $H_G$ is redundancy-free, all its coefficients have magnitude at most one, and its anticommutation degree $d$ satisfies
--
--   $$\frac n2-1\le d\le7n\qquad(35),\qquad c_1\le\beta\sqrt d\le c_2,$$
--
--   so that $\beta=\Theta(d^{-1/2})$ with constants independent of $G$.
--
--   The block size $n$ is fixed before the graph and does not depend on the number of vertices $N$.
--
--   Differences from the source:
--   - reading: approximating Z_{n,G}(β) within a factor of two is NP-hard → the promise problem YES: Z_{n,G} ≥ 4q, NO: Z_{n,G} < q (q a positive binary rational) is NP-hard under polynomial-time many-one reductions, for every admissible rule fixing the colouring and orientation; reason: an approximator f with Z/2 ≤ f ≤ 2Z decides it by comparing f with 2q; H_G depends on the colouring and orientation, which the rule supplies
--   - reading: a cubic graph G on N vertices (structural clauses) → 0 < N; reason: for the empty graph H_G has no terms and d = 0, so (35) is meaningless; cubic graphs are nonempty in the reduction
--   - reading: redundancy-free; β = Θ(d^{−1/2}) with constants independent of G → Pauli redundancy-free (no nonempty product of distinct terms is scalar); constants c_1, c_2 chosen before n and G; reason: the paper's argument (p. 13) shows the absence of relations, which implies the trace condition; β√d ∈ [b√(1/2 − 1/n), b√7] is uniform in n ≥ 16
--   - generalization: a proper 4-colouring of G with a distinct nonzero field element per colour → any nonzero field elements α_v with α_u ≠ α_v on adjacent vertices (any number of distinct values); reason: Appendix C (p. 35) uses only that adjacent blocks carry different nonzero elements (α_u + α_v ≠ 0); every 4-colouring assignment is such a choice
-- source:
--   arXiv:2610.03697v1, Theorem 2, p. 14 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Theorem 2, p. 14; Section IV F, pp. 13-16)

import Mathlib
import Definitions.hex_27.hex_db.Def_RedundancyFreeHam_Glass
import Definitions.hex_60.hex_41.Def_SingleInteraction_Supplement_Classes

open OAI.ContinuumCoulomb SingleInteraction.Supplement

namespace RedundancyFreeHam

/-- **Theorem 2** (arXiv:2610.03697v1, p. 14). There are positive integers `t ≤ b` and `n_0`, and
constants `0 < c_1 ≤ c_2`, such that for every power of four `n = 4^s ≥ n_0`:
1. for every admissible rule choosing the field elements and the orientation, approximating
   `Z_{n,G}(β)` within a factor of two on cubic graphs `G` is NP-hard: the promise problem
   `Z_{n,G} ≥ 4q` versus `Z_{n,G} < q` is NP-hard under polynomial-time many-one reductions;
2. for every nonempty cubic graph `G` (admissible data), `H_G` is redundancy-free, has
   coefficients of magnitude at most one, and its anticommutation degree `d` satisfies
   `n/2 − 1 ≤ d ≤ 7n` (Eq. (35)) and `c_1 ≤ β √d ≤ c_2` (`β = b/√n = Θ(d^{−1/2})` with
   constants independent of `G`).
The block size `n` does not depend on the graph. -/
theorem theorem_2 :
    ∃ t b n₀ : ℕ, 0 < t ∧ t ≤ b ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ s : ℕ, n₀ ≤ 4 ^ s →
        (∀ ρ : GlassRule s, ρ.Admissible → NPHard cutCodec.encode (glassPromise s t b ρ)) ∧
        ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (α : Fin N → GF s) (ori : Fin N → Fin N → Bool),
          0 < N → IsCubic G → GlassAdmissible G α ori →
          PauliRedundancyFree (glassString (G := G) (ori := ori) α) ∧
          (∀ T : GTerm G ori s, |glassCoeff (G := G) (ori := ori) (s := s) t b T| ≤ 1) ∧
          ((4 : ℝ) ^ s / 2 - 1 ≤ acDegree (glassString (G := G) (ori := ori) α)) ∧
          acDegree (glassString (G := G) (ori := ori) α) ≤ 7 * 4 ^ s ∧
          c₁ ≤ glassBeta s b * Real.sqrt (acDegree (glassString (G := G) (ori := ori) α)) ∧
          glassBeta s b * Real.sqrt (acDegree (glassString (G := G) (ori := ori) α)) ≤ c₂ := by sorry

end RedundancyFreeHam
