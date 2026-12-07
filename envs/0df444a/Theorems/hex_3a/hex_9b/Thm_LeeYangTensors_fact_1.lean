-- Prove2me | Theorems.hex_3a.hex_9b.Thm_LeeYangTensors_fact_1
-- name    : LeeYangTensors.fact_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:50.888439+00:00
-- url     : https://prove2.me/theorems/3a9b0d25-be01-5794-be7a-89f601bd9487
-- title:
--   Fact 1: Gibbs states of Suzuki-Fisher Hamiltonians lie in $LY(1)$
-- statement:
--   Let $H\in SF(n)$ be a Suzuki-Fisher Hamiltonian on any interaction graph with $n$ vertices (Definition 2). Then for every inverse temperature $\beta\ge0$ the thermal Gibbs state
--
--   $$
--   \rho=\frac{e^{-\beta H}}{\operatorname{Tr}(e^{-\beta H})}
--   $$
--
--   is contained in $LY(1)$.
--
--   This result of Suzuki and Fisher (1971), re-proved in the paper's tensor language, is the source of radius-one Lee-Yang tensors among quantum many-body states, and Corollary 3 rests on it.
--
--   **Formalization Note** $e^{-\beta H}$ is the matrix exponential `NormedSpace.exp`; the graph is arbitrary (no connectivity assumption).
--
--   Differences from the source: none.
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Fact 1, p. 17 (Definition 2, Eqs. (53)-(56))

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit
import Definitions.hex_1c.hex_bb.Def_LeeYangTensors_Hamiltonians

namespace LeeYangTensors

theorem fact_1 {n : ℕ} (H : QubitMatrix n) (hH : IsSF H) (β : ℝ) (hβ : 0 ≤ β) :
    IsLY 1 (opTensor (gibbsState β H)) := by sorry

end LeeYangTensors
