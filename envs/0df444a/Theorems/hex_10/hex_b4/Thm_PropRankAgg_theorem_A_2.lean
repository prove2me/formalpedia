-- Prove2me | Theorems.hex_10.hex_b4.Thm_PropRankAgg_theorem_A_2
-- name    : PropRankAgg.theorem_A_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:03.395144+00:00
-- url     : https://prove2.me/theorems/10b45b26-4ec8-577f-b398-3acf9a860a4e
-- title:
--   Theorem A.2 — RMES is well-defined and satisfies rank-priceability
-- statement:
--   For every profile $R$ on any number $m$ of candidates: (a) in every round $i \in \{1, \dots, m-2\}$ reached after buying a candidate in each previous round, some remaining candidate has a finite price; (b) RMES produces at least one output ranking on $R$; (c) every ranking RMES can output on $R$ (any tie-breaking) is rank-priceable for $R$.
--
--   Differences from the source:
--   - encoding: candidates C = {x1, …, xm}; rankings are strict linear orders, ℛ the set of all m! of them → candidates Fin m; a ranking is the published ManipPotential.Ranking m = Equiv.Perm (Fin m), read as a position map (r x = 0-based position of x); reason: each strict linear order on m candidates is exactly one such permutation; same instances
--   - encoding: 1-based rounds i with X_i = {x_i, …, x_m} and x_i the i-th candidate → 0-based k = i − 1, X_i = laterCands o k, x_i = o.symm ⟨k, _⟩; reason: index shift only
--   - generalization: RMES(R) is one ranking chosen with a fixed tie-breaking order → every ranking RMES can output on R under some tie-breaking (a relation); reason: the paper states that all results also hold for the set-valued view (§2, p. 4); the output for any fixed tie-breaking order is one of these, so the Lean statement specializes to the source claim
--   - reading: ρ_x is 'the value ρ' with ∑_≻ min(ρ b_1(≻) u, b_i(≻), u) = m − i (ρ_x = ∞ if none) → the least ρ ≥ 0 solving the equation (IsRMESPrice); no solution ⇔ ρ_x = ∞; reason: the left side is continuous and nondecreasing in ρ, so all solutions give the same payments; the least one is the canonical price
--   - reading: 'RMES is well-defined' → (a) the round-wise statement of Claim 1 (a finite price exists in every round i ≤ m − 2 reached by a partial run) and (b) every profile has an RMES run; reason: Claim 1 of the proof defines well-definedness round by round; (b) is its consequence that the rule always produces a ranking
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Theorem A.2, p. 23 (PDF 24)

import Mathlib
import Definitions.hex_cf.hex_ad.Def_PropRankAgg_Profile
import Definitions.hex_a6.hex_95.Def_PropRankAgg_RankPriceable
import Definitions.hex_4d.hex_30.Def_PropRankAgg_RMES

open ManipPotential

namespace PropRankAgg

/-- **Theorem A.2** (arXiv:2508.16177v2, p. 23, PDF 24). RMES is well-defined and satisfies
rank-priceability. For every profile `R` on any number `m` of candidates:
* (well-defined, round by round) in every round `i ∈ {1, …, m - 2}` reached after buying a
  candidate in each previous round, some remaining candidate `x` has a finite price `ρ_x`;
* (well-defined, as a rule) RMES produces at least one output ranking on `R`;
* (rank-priceable) every ranking RMES can output on `R` (any tie-breaking) is rank-priceable for `R`.

**Formalization Note** Round `i = k + 1 ≤ m - 2` is `k + 3 ≤ m`; a run of the first `k` rounds is
`IsRMESPartialRun R o ρ k`, after which `X_i = laterCands o k`. -/
theorem theorem_A_2 {m : ℕ} (R : Ranking m → ℝ) (hR : IsProfile R) :
    (∀ (o : Ranking m) (ρ : ℕ → ℝ) (k : ℕ), k + 3 ≤ m → IsRMESPartialRun R o ρ k →
      ∃ x ∈ laterCands o k, ∃ ρx : ℝ,
        IsRMESPrice (rmesBudget R o ρ 0) (rmesBudget R o ρ k) x (laterCands o k)
          ((m : ℝ) - ((k : ℝ) + 1)) ρx) ∧
    (∃ (o : Ranking m) (ρ : ℕ → ℝ), IsRMESRun R o ρ) ∧
    ∀ (o : Ranking m) (ρ : ℕ → ℝ), IsRMESRun R o ρ → RankPriceable R o := by sorry

end PropRankAgg
