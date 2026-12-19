-- Prove2me | Theorems.hex_18.hex_bf.Thm_BoundedRandDistortion_claim_B_5_inconsistent_mixture
-- name    : BoundedRandDistortion.claim_B_5_inconsistent_mixture
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:59.855702+00:00
-- url     : https://prove2.me/theorems/18bf2f96-54f6-5d77-b45b-a4d090476620
-- title:
--   Claim B.5 — the inconsistent-case mixture is below $3$
-- statement:
--   With the parameters of Claim B.4, for every integer $k\ge7$: $\mu(3+28\varepsilon_1-2\alpha\tilde\beta)+(1-\mu)(1+2\lambda(\frac12+\tilde\beta,k,\varepsilon_2))(\frac4{1/2+\tilde\beta}-3)<3$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.08871v2, Claim B.5, p. 47 (PDF 49)

import Definitions.hex_89.hex_aa.Def_BoundedRandDistortion_lam

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Claim B.5 (PDF p. 49). With `α = L_k/24`, `β̃ = L_k/9`, `ε₁ = L_k³/150000`, `ε₂ = 1/k` and
`μ = 1 − L_k²/2000`, for every integer `k ≥ 7`:
`μ (3 + 28ε₁ − 2αβ̃) + (1 − μ)(1 + 2λ(1/2 + β̃, k, ε₂))(4/(1/2 + β̃) − 3) < 3`. -/
theorem claim_B_5_inconsistent_mixture (k : ℕ) (hk : 7 ≤ k) :
    (1 - 1 / 2000 * Lk k ^ 2) *
        (3 + 28 * (1 / 150000 * Lk k ^ 3) - 2 * (1 / 24 * Lk k) * (1 / 9 * Lk k)) +
      (1 - (1 - 1 / 2000 * Lk k ^ 2)) *
        ((1 + 2 * lam (1 / 2 + 1 / 9 * Lk k) k (1 / (k : ℝ))) *
          (4 / (1 / 2 + 1 / 9 * Lk k) - 3)) < 3 := by sorry

end BoundedRandDistortion
