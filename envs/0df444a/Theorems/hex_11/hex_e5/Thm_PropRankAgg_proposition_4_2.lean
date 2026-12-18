-- Prove2me | Theorems.hex_11.hex_e5.Thm_PropRankAgg_proposition_4_2
-- name    : PropRankAgg.proposition_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:44.178048+00:00
-- url     : https://prove2.me/theorems/11e5c72b-5411-54ce-af82-c34d3777d123
-- title:
--   Proposition 4.2 — rank-priceability implies uPJR
-- statement:
--   If a ranking $\rhd$ is rank-priceable for a profile $R$, then $\rhd$ satisfies uPJR for $R$.
--
--   Differences from the source:
--   - encoding: candidates C = {x1, …, xm}; rankings are strict linear orders, ℛ the set of all m! of them → candidates Fin m; a ranking is the published ManipPotential.Ranking m = Equiv.Perm (Fin m), read as a position map (r x = 0-based position of x); reason: each strict linear order on m candidates is exactly one such permutation; same instances
--   - encoding: rank-priceability conditions (1) and (3) indexed by the 1-based position i of x_i in ▷ (cost m − i, set {x_i, …, x_m}) → payments indexed by the candidate x : Fin m, with i = o x + 1, {x_i, …, x_m} = laterCands o (o x) and m − i computed in ℝ as m − (o x + 1); reason: x ↦ its position is a bijection, so the conditions range over the same instances; index shift only
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Proposition 4.2, p. 8 (PDF 9)

import Mathlib
import Definitions.hex_cf.hex_ad.Def_PropRankAgg_Profile
import Definitions.hex_46.hex_7d.Def_PropRankAgg_UPJR
import Definitions.hex_a6.hex_95.Def_PropRankAgg_RankPriceable

open ManipPotential

namespace PropRankAgg

/-- **Proposition 4.2** (arXiv:2508.16177v2, p. 8, PDF 9). If a ranking is rank-priceable for a
profile, it also satisfies uPJR for that profile. -/
theorem proposition_4_2 {m : ℕ} (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (ho : RankPriceable R o) : UPJR R o := by sorry

end PropRankAgg
