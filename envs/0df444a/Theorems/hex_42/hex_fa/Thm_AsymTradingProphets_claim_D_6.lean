-- Prove2me | Theorems.hex_42.hex_fa.Thm_AsymTradingProphets_claim_D_6
-- name    : AsymTradingProphets.claim_D_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:59.8767+00:00
-- url     : https://prove2.me/theorems/42fa6aca-cb89-577b-9475-0c9461fa6336
-- title:
--   Claim D.6 — for every realization of the steps, X_τ ≤ U_τ − min{0, min_{t∈[τ]} U_t}
-- statement:
--   Claim D.6 (arXiv:2607.01516v1, p. 32). For every realization of steps $\xi_t\in\{-1,0,1\}$ ($t\in[\tau]$), the walk $X$ on $[0,B]$ with blocked steps and the unbounded walk $U$, both from $B_0\in[0,B]$, satisfy $X_\tau\le U_\tau-\min\{0,\min_{t\in[\tau]}U_t\}$.
--
--   Differences from the source:
--   - generalization: realizations of Algorithm 3's attempted actions ξ_t, t ∈ [τ], with X_0 = U_0 = B0 → every step sequence with ξ_t ∈ {-1, 0, 1} for t ∈ [τ], every τ ∈ ℕ and every B0 ≤ B; reason: each realization of Algorithm 3's ξ is such a sequence, so the source claim is a special case; the paper's proof uses only these properties
--   - encoding: min{0, min_{t∈[τ]} U_t} → runningMinZero (freeWalk B0 ξ) τ = fold of min over t ∈ [1, τ] starting from 0; reason: same value, including 0 for τ = 0
-- source:
--   arXiv:2607.01516v1, Claim D.6, p. 32 (PDF 32)

import Mathlib
import Definitions.hex_66.hex_7f.Def_AsymTradingProphets_LargeCap
set_option autoImplicit false

open MeasureTheory

namespace AsymTradingProphets

/-- Claim D.6 (arXiv:2607.01516v1, p. 32). For any realization of the steps `ξ_t ∈ {-1, 0, 1}`
(`t ∈ [τ]`), the walk `X` on `[0, B]` with blocked steps and the unbounded walk `U`, both started at
`B0 ∈ [0, B]`, satisfy `X_τ ≤ U_τ - min{0, min_{t ∈ [τ]} U_t}`. -/
theorem claim_D_6 (B B0 : ℕ) (hB0 : B0 ≤ B) (ξ : ℕ → ℤ) (τ : ℕ)
    (hξ : ∀ t, 1 ≤ t → t ≤ τ → ξ t = -1 ∨ ξ t = 0 ∨ ξ t = 1) :
    boundedWalk B B0 ξ τ ≤ freeWalk B0 ξ τ - runningMinZero (freeWalk B0 ξ) τ := by sorry

end AsymTradingProphets
