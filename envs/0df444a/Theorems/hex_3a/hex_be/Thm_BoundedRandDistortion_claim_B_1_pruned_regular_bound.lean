-- Prove2me | Theorems.hex_3a.hex_be.Thm_BoundedRandDistortion_claim_B_1_pruned_regular_bound
-- name    : BoundedRandDistortion.claim_B_1_pruned_regular_bound
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:52.420811+00:00
-- url     : https://prove2.me/theorems/3abe416b-e57f-5354-829d-227db76d4847
-- title:
--   Claim B.1 — $1+2\lambda(\frac12+\tilde\beta,k,\frac1k)\le3-L_k+L_k^2\le3$
-- statement:
--   Let $\tilde\beta=\frac19L_k$ and $\varepsilon_2=\frac1k$ with $L_k=\ln(k/4)/k$. For every integer $k\ge7$: $1+2\lambda(\frac12+\tilde\beta,k,\varepsilon_2)\le3-L_k+L_k^2\le3$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.08871v2, Claim B.1, p. 44 (PDF 46)

import Definitions.hex_89.hex_aa.Def_BoundedRandDistortion_lam

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Claim B.1 (PDF p. 46). With `β̃ = L_k/9` and `ε₂ = 1/k`, for every integer `k ≥ 7`:
`1 + 2λ(1/2 + β̃, k, ε₂) ≤ 3 − L_k + L_k² ≤ 3`. -/
theorem claim_B_1_pruned_regular_bound (k : ℕ) (hk : 7 ≤ k) :
    1 + 2 * lam (1 / 2 + 1 / 9 * Lk k) k (1 / (k : ℝ)) ≤ 3 - Lk k + Lk k ^ 2 ∧
      3 - Lk k + Lk k ^ 2 ≤ 3 := by sorry

end BoundedRandDistortion
