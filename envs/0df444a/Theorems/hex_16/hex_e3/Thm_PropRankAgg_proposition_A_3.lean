-- Prove2me | Theorems.hex_16.hex_e3.Thm_PropRankAgg_proposition_A_3
-- name    : PropRankAgg.proposition_A_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:58.996631+00:00
-- url     : https://prove2.me/theorems/16e37f3e-4901-50e1-b5e4-aef55938e9f6
-- title:
--   Proposition A.3 — RMES buys its first $\lfloor m/4 \rfloor$ candidates by initial-budget Borda score
-- statement:
--   Fix a profile $R$ on $m$ candidates and a ranking $\rhd = x_1, \dots, x_m$ chosen by RMES. For all $i \in \{1, \dots, \lfloor m/4 \rfloor\}$, $\rho_{x_i} = \frac{m - i}{U(b_1, x_i, \{x_i, \dots, x_m\})}$ and $x_i \in \arg\max_{x \in \{x_i, \dots, x_m\}} U(b_1, x, \{x_i, \dots, x_m\})$.
--
--   Differences from the source:
--   - encoding: candidates C = {x1, …, xm}; rankings are strict linear orders, ℛ the set of all m! of them → candidates Fin m; a ranking is the published ManipPotential.Ranking m = Equiv.Perm (Fin m), read as a position map (r x = 0-based position of x); reason: each strict linear order on m candidates is exactly one such permutation; same instances
--   - encoding: 1-based rounds i with X_i = {x_i, …, x_m} and x_i the i-th candidate → 0-based k = i − 1, X_i = laterCands o k, x_i = o.symm ⟨k, _⟩; reason: index shift only
--   - generalization: RMES(R) is one ranking chosen with a fixed tie-breaking order → every ranking RMES can output on R under some tie-breaking (a relation); reason: the paper states that all results also hold for the set-valued view (§2, p. 4); the output for any fixed tie-breaking order is one of these, so the Lean statement specializes to the source claim
--   - reading: ρ_x is 'the value ρ' with ∑_≻ min(ρ b_1(≻) u, b_i(≻), u) = m − i (ρ_x = ∞ if none) → the least ρ ≥ 0 solving the equation (IsRMESPrice); no solution ⇔ ρ_x = ∞; reason: the left side is continuous and nondecreasing in ρ, so all solutions give the same payments; the least one is the canonical price
--   - reading: x_i = arg max_{x ∈ {x_i, …, x_m}} U(b_1, x, {x_i, …, x_m}) → x_i is a maximizer: U(b_1, y, X_i) ≤ U(b_1, x_i, X_i) for all y ∈ X_i; reason: the argmax may contain several candidates; equality with a set is read as membership
--   - encoding: i ∈ {1, …, ⌊m/4⌋} → k + 1 ≤ m / 4 with natural-number division; reason: ℕ division is the floor
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Proposition A.3, p. 24 (PDF 25)

import Mathlib
import Definitions.hex_cf.hex_ad.Def_PropRankAgg_Profile
import Definitions.hex_4d.hex_30.Def_PropRankAgg_RMES

open ManipPotential

namespace PropRankAgg

/-- **Proposition A.3** (arXiv:2508.16177v2, p. 24, PDF 25). Fix a profile `R` on `m` candidates and
let `▷ = x₁, …, x_m` be a ranking chosen by RMES. For all `i ∈ {1, …, ⌊m/4⌋}`,
`ρ_{x_i} = (m - i) / U(b₁, x_i, {x_i, …, x_m})` and `x_i ∈ argmax_{x ∈ {x_i, …, x_m}} U(b₁, x, {x_i, …, x_m})`.

**Formalization Note** Round `i = k + 1`; `i ≤ ⌊m/4⌋` is `k + 1 ≤ m / 4` (natural-number division).
`ρ k` is the price `ρ_{x_i}` at which RMES bought `x_i`. The printed "`x_i = arg max`" is read as
membership in the argmax (ties are possible). -/
theorem proposition_A_3 {m : ℕ} (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (ρ : ℕ → ℝ) (hrun : IsRMESRun R o ρ) (k : ℕ) (hk : k < m) (hkm : k + 1 ≤ m / 4) :
    ρ k = ((m : ℝ) - ((k : ℝ) + 1)) /
        borda (rmesBudget R o ρ 0) (o.symm ⟨k, hk⟩) (laterCands o k) ∧
      ∀ y ∈ laterCands o k,
        borda (rmesBudget R o ρ 0) y (laterCands o k) ≤
          borda (rmesBudget R o ρ 0) (o.symm ⟨k, hk⟩) (laterCands o k) := by sorry

end PropRankAgg
