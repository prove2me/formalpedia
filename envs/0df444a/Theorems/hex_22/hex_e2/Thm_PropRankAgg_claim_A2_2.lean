-- Prove2me | Theorems.hex_22.hex_e2.Thm_PropRankAgg_claim_A2_2
-- name    : PropRankAgg.claim_A2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:03.208547+00:00
-- url     : https://prove2.me/theorems/22e2e903-8414-563e-bb69-f2b892096869
-- title:
--   Claim 2 in the proof of Theorem A.2 — RMES satisfies rank-priceability
-- statement:
--   For every profile $R$, every ranking RMES can output on $R$ (any tie-breaking) is rank-priceable for $R$.
--
--   Differences from the source:
--   - encoding: candidates C = {x1, …, xm}; rankings are strict linear orders, ℛ the set of all m! of them → candidates Fin m; a ranking is the published ManipPotential.Ranking m = Equiv.Perm (Fin m), read as a position map (r x = 0-based position of x); reason: each strict linear order on m candidates is exactly one such permutation; same instances
--   - encoding: 1-based rounds i with X_i = {x_i, …, x_m} and x_i the i-th candidate → 0-based k = i − 1, X_i = laterCands o k, x_i = o.symm ⟨k, _⟩; reason: index shift only
--   - generalization: RMES(R) is one ranking chosen with a fixed tie-breaking order → every ranking RMES can output on R under some tie-breaking (a relation); reason: the paper states that all results also hold for the set-valued view (§2, p. 4); the output for any fixed tie-breaking order is one of these, so the Lean statement specializes to the source claim
--   - reading: ρ_x is 'the value ρ' with ∑_≻ min(ρ b_1(≻) u, b_i(≻), u) = m − i (ρ_x = ∞ if none) → the least ρ ≥ 0 solving the equation (IsRMESPrice); no solution ⇔ ρ_x = ∞; reason: the left side is continuous and nondecreasing in ρ, so all solutions give the same payments; the least one is the canonical price
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Claim 2 in the proof of Theorem A.2, p. 24 (PDF 25)

import Mathlib
import Definitions.hex_cf.hex_ad.Def_PropRankAgg_Profile
import Definitions.hex_a6.hex_95.Def_PropRankAgg_RankPriceable
import Definitions.hex_4d.hex_30.Def_PropRankAgg_RMES

open ManipPotential

namespace PropRankAgg

/-- **Claim 2 in the proof of Theorem A.2** (arXiv:2508.16177v2, p. 24, PDF 25): RMES satisfies
rank-priceability — every ranking that RMES can output on a profile `R` (any tie-breaking) is
rank-priceable for `R`. -/
theorem claim_A2_2 {m : ℕ} (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m) (ρ : ℕ → ℝ)
    (hrun : IsRMESRun R o ρ) : RankPriceable R o := by sorry

end PropRankAgg
