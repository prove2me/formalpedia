-- Prove2me | Theorems.hex_01.hex_30.Thm_PropRankAgg_claim_A2_1
-- name    : PropRankAgg.claim_A2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:58.8359+00:00
-- url     : https://prove2.me/theorems/0130ae6a-4584-558d-af0e-4c7ba7cbb95f
-- title:
--   Claim 1 in the proof of Theorem A.2 — RMES is well-defined: some remaining candidate has a finite price
-- statement:
--   Let $R$ be a profile. In every round $i \in \{1, \dots, m-2\}$ of RMES in which a candidate was bought in all previous rounds, some candidate $x \in X_i$ has a finite price $\rho_x < \infty$.
--
--   Differences from the source:
--   - encoding: candidates C = {x1, …, xm}; rankings are strict linear orders, ℛ the set of all m! of them → candidates Fin m; a ranking is the published ManipPotential.Ranking m = Equiv.Perm (Fin m), read as a position map (r x = 0-based position of x); reason: each strict linear order on m candidates is exactly one such permutation; same instances
--   - encoding: 1-based rounds i with X_i = {x_i, …, x_m} and x_i the i-th candidate → 0-based k = i − 1, X_i = laterCands o k, x_i = o.symm ⟨k, _⟩; reason: index shift only
--   - reading: ρ_x is 'the value ρ' with ∑_≻ min(ρ b_1(≻) u, b_i(≻), u) = m − i (ρ_x = ∞ if none) → the least ρ ≥ 0 solving the equation (IsRMESPrice); no solution ⇔ ρ_x = ∞; reason: the left side is continuous and nondecreasing in ρ, so all solutions give the same payments; the least one is the canonical price
--   - reading: 'fix some round i and assume that a candidate was bought in all previous rounds' → IsRMESPartialRun R o ρ k: the first k positions of o hold candidates bought by valid RMES rounds at prices ρ 0, …, ρ (k − 1); then X_i = laterCands o k; reason: makes the induction hypothesis of the proof explicit; laterCands o k depends only on the first k positions
--   - generalization: the rounds of RMES(R) run with a fixed tie-breaking order → any partial run (IsRMESPartialRun) whose earlier rounds each bought some candidate of least price, with ties broken arbitrarily; reason: the paper states that all results also hold for the set-valued view (§2, p. 4); the fixed-tie-break run is one of these partial runs, so the Lean statement specializes to the source claim
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Claim 1 in the proof of Theorem A.2, p. 23 (PDF 24)

import Mathlib
import Definitions.hex_cf.hex_ad.Def_PropRankAgg_Profile
import Definitions.hex_4d.hex_30.Def_PropRankAgg_RMES

open ManipPotential

namespace PropRankAgg

/-- **Claim 1 in the proof of Theorem A.2** (arXiv:2508.16177v2, p. 23, PDF 24): RMES is
well-defined, i.e. for each round `i ∈ {1, …, m - 2}` in which a candidate was bought in all
previous rounds, there is a candidate `x ∈ X_i` with `ρ_x < ∞`.

**Formalization Note** Round `i = k + 1` with `i ≤ m - 2` is `k + 3 ≤ m`. "A candidate was bought in
all previous rounds" is `IsRMESPartialRun R o ρ k` (the first `k` positions of `o` hold the candidates
bought, at their prices), and then `X_i = laterCands o k`. `ρ_x < ∞` means that `x` has an RMES
price (the least `ρ ≥ 0` at which the rankings' payments for `x` reach `m - i`). -/
theorem claim_A2_1 {m : ℕ} (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m) (ρ : ℕ → ℝ)
    (k : ℕ) (hk : k + 3 ≤ m) (hrun : IsRMESPartialRun R o ρ k) :
    ∃ x ∈ laterCands o k, ∃ ρx : ℝ,
      IsRMESPrice (rmesBudget R o ρ 0) (rmesBudget R o ρ k) x (laterCands o k)
        ((m : ℝ) - ((k : ℝ) + 1)) ρx := by sorry

end PropRankAgg
