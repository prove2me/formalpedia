-- Prove2me | Theorems.hex_39.hex_f1.Thm_PropRankAgg_theorem_4_5
-- name    : PropRankAgg.theorem_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:53.635841+00:00
-- url     : https://prove2.me/theorems/39f184a4-d4a9-51af-bc80-4b187aa722a4
-- title:
--   Theorem 4.5 — the Proportional Sequential Borda rule satisfies rank-priceability
-- statement:
--   For every profile $R$ on any number $m$ of candidates, every ranking that the Proportional Sequential Borda rule can output on $R$ (any tie-breaking) is rank-priceable for $R$.
--
--   Differences from the source:
--   - encoding: candidates C = {x1, …, xm}; rankings are strict linear orders, ℛ the set of all m! of them → candidates Fin m; a ranking is the published ManipPotential.Ranking m = Equiv.Perm (Fin m), read as a position map (r x = 0-based position of x); reason: each strict linear order on m candidates is exactly one such permutation; same instances
--   - encoding: 1-based rounds i with X_i = {x_i, …, x_m} and x_i the i-th candidate → 0-based k = i − 1, X_i = laterCands o k, x_i = o.symm ⟨k, _⟩; reason: index shift only
--   - generalization: PSB(R) is one ranking chosen with a fixed tie-breaking order → every ranking PSB can output on R under some tie-breaking (a relation); reason: the paper states that all results also hold for the set-valued view (§2, p. 4); the output for any fixed tie-breaking order is one of these, so the Lean statement specializes to the source claim
--   - encoding: PSB payment (m − i) u(≻, x*, X_i) b_i(≻) / U(b_i, x*, X_i), undefined when U = 0 → Lean division with t / 0 = 0 (payment 0); reason: U = 0 only in round m, where the proof sets π(≻, x_m) = 0, or in a zero-budget state; the rule is unchanged wherever the printed formula is defined
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Theorem 4.5, p. 10 (PDF 11)

import Mathlib
import Definitions.hex_cf.hex_ad.Def_PropRankAgg_Profile
import Definitions.hex_a6.hex_95.Def_PropRankAgg_RankPriceable
import Definitions.hex_a5.hex_4e.Def_PropRankAgg_PSB

open ManipPotential

namespace PropRankAgg

/-- **Theorem 4.5** (arXiv:2508.16177v2, p. 10, PDF 11). The Proportional Sequential Borda rule
satisfies rank-priceability: for every profile `R` on any number `m` of candidates, every ranking
that PSB can output on `R` (any tie-breaking) is rank-priceable for `R`. -/
theorem theorem_4_5 {m : ℕ} (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (ho : IsPSBOutput R o) : RankPriceable R o := by sorry

end PropRankAgg
