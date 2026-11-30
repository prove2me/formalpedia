-- Prove2me | Theorems.hex_24.hex_1e.Thm_PauliMixedness_Randomized_Aux_base_tester
-- name    : PauliMixedness.Randomized.Aux.base_tester
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:54:12.974136+00:00
-- url     : https://prove2.me/theorems/241eba3d-4f12-5be4-96dd-1a42ff25e763
-- title:
--   Algorithm 1 with constant error
-- statement:
--   There is an absolute constant $C>0$ such that for every $N\ge1$ and $0<\varepsilon\le2$ there is a nonadaptive Pauli protocol using at most
--
--   $$C\,N^5\,\frac{(\sqrt{10})^N}{\varepsilon^2}$$
--
--   copies that accepts $\rho_{\rm mm}$ with probability at least $3/4$ and accepts every density matrix $\rho$ with $\|\rho-\rho_{\rm mm}\|_1\ge\varepsilon$ with probability at most $1/4$.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Near-Optimal Mixedness Testing with Pauli Measurements, STOC 2027 submission #231, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/231.pdf, Algorithm 1 p.15 and proof of Theorem 1.1 pp.16-17

import Definitions.hex_b5.hex_e9.Def_PauliMixedness_Randomized_Protocol

namespace PauliMixedness.Randomized.Aux

/-- Algorithm 1 with constant error (proof of Theorem 1.1, pp.16–17): for ε ≤ 2 a
nonadaptive Pauli protocol with O(N^5 (√10)^N / ε²) copies accepts the maximally mixed
state with probability ≥ 3/4 and every ε-far state with probability ≤ 1/4. -/
theorem base_tester :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 2 →
      ∃ (n : ℕ) (A : PauliProtocol N n),
        (n : ℝ) ≤ C * (N : ℝ)^5 * Real.sqrt 10 ^ N / ε^2 ∧
        3 / 4 ≤ acceptProbability A (maximallyMixed N) ∧
        ∀ ρ : Operator N, QAlgorithms.IsDensityMatrix ρ →
          ε ≤ QAlgorithms.traceNorm (ρ - maximallyMixed N) →
          acceptProbability A ρ ≤ 1 / 4 := by sorry

end PauliMixedness.Randomized.Aux
