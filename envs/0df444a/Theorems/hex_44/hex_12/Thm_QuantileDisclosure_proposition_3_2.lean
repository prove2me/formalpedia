-- Prove2me | Theorems.hex_44.hex_12.Thm_QuantileDisclosure_proposition_3_2
-- name    : QuantileDisclosure.proposition_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:39.216484+00:00
-- url     : https://prove2.me/theorems/44125f63-f074-5f29-b374-7665db94a60d
-- title:
--   Proposition 3.2 — explicit bounds on the optimal ratio
-- statement:
--   For every $K\ge1$, $1+1/(4K)\le\Gamma^*_K\le1+1/K$. These explicit inequalities imply the paper's $1+\Theta(1/K)$ conclusion.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.01066v1, Proposition 3.2, p. 12 (PDF 12)

import Definitions.hex_e7.hex_2b.Def_QuantileDisclosure_Fixed

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Proposition 3.2 (p. 12), the explicit bounds implying the stated
`1+Θ(1/K)` behavior. -/
theorem proposition_3_2 (K : ℕ) (hK : 0 < K) (Γ : ℝ) (hΓ : IsGammaStar K Γ) :
    1 + 1 / (4 * (K : ℝ)) ≤ Γ ∧ Γ ≤ 1 + 1 / (K : ℝ) := by sorry

end QuantileDisclosure
