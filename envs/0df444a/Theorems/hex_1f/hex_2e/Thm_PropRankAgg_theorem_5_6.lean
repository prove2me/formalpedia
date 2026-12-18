-- Prove2me | Theorems.hex_1f.hex_2e.Thm_PropRankAgg_theorem_5_6
-- name    : PropRankAgg.theorem_5_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:14.265481+00:00
-- url     : https://prove2.me/theorems/1f2eae08-70f4-57f8-83fe-17921c3b6a4a
-- title:
--   Theorem 5.6 — FB (ratio-minimizing flows) guarantees every subprofile $S$ average utility $\ge \binom m2 |S|/4 - 3/16$
-- statement:
--   Let $R$ be a profile on $m$ candidates and $\rhd$ a ranking chosen by the Flow-adjusting Borda rule (any tie-breaking; in each round a maximum flow minimizing the maximum cost-per-utility ratio). For every subprofile $S$ of $R$, $\frac{1}{|S|}\sum_{\succ} S(\succ) u(\succ, \rhd) \ge \binom m2 \frac{|S|}4 - \frac3{16}$, stated as $\sum_{\succ} S(\succ) u(\succ, \rhd) \ge |S|\left(\binom m2 \frac{|S|}4 - \frac3{16}\right)$.
--
--   Differences from the source:
--   - encoding: candidates C = {x1, …, xm}; rankings are strict linear orders, ℛ the set of all m! of them → candidates Fin m; a ranking is the published ManipPotential.Ranking m = Equiv.Perm (Fin m), read as a position map (r x = 0-based position of x); reason: each strict linear order on m candidates is exactly one such permutation; same instances
--   - encoding: 1-based rounds i with X_i = {x_i, …, x_m} and x_i the i-th candidate → 0-based k = i − 1, X_i = laterCands o k, x_i = o.symm ⟨k, _⟩; reason: index shift only
--   - generalization: FB(R) is one ranking chosen with a fixed tie-breaking order → every ranking FB can output on R under some tie-breaking (and any ratio-minimizing maximum flow when several exist) (a relation); reason: the paper states that all results also hold for the set-valued view (§2, p. 4); the output for any fixed tie-breaking order is one of these, so the Lean statement specializes to the source claim
--   - encoding: a flow is f : E → ℝ≥0 on the edges of G_{x*}; candidate vertices only for y ∈ X_i \ {x*} → f : V → V → ℝ vanishing off E; FBVertex m has a candidate vertex for every y ∈ C, those outside X_i \ {x*} isolated; reason: functions vanishing off E are functions on E; isolated vertices carry no flow and change no flow value
--   - encoding: max_≻ f(s, v_≻) / (b_i(≻) u(≻, x*, X_i)) with 0/0 = 0 → Finset.sup' over all rankings with Lean's t / 0 = 0; reason: in any flow of G_{x*} a ranking with b_i(≻) u(≻, x*, X_i) = 0 carries zero flow, so the only zero denominators are 0/0
--   - generalization: (1/|S|) ∑_≻ S(≻) u(≻, ▷) ≥ C(m,2)·|S|/4 − 3/16 for every subprofile S → |S| · (C(m,2)·|S|/4 − 3/16) ≤ ∑_≻ S(≻) u(≻, ▷) for every subprofile S; reason: equivalent for |S| > 0 (multiply by |S|); at |S| = 0 the printed left side is undefined and the Lean inequality reads 0 ≤ 0, so it specializes to the source claim
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Theorem 5.6, p. 17 (PDF 18)

import Mathlib
import Definitions.hex_cf.hex_ad.Def_PropRankAgg_Profile
import Definitions.hex_1c.hex_84.Def_PropRankAgg_FB

open ManipPotential

namespace PropRankAgg

/-- **Theorem 5.6** (arXiv:2508.16177v2, p. 17, PDF 18). Let `R` be a profile on `m` candidates and
`▷` a ranking chosen by the Flow-adjusting Borda rule (any tie-breaking; in each round a maximum
flow minimizing the maximum cost-per-utility ratio, as in the rule's definition). For every
subprofile `S` of `R`,
`(1/|S|) ∑_{≻ ∈ ℛ} S(≻) u(≻, ▷) ≥ C(m,2) · |S|/4 - 3/16`.

**Formalization Note** Stated multiplied by `|S|`:
`∑_{≻} S(≻) u(≻, ▷) ≥ |S| · (C(m,2) · |S|/4 - 3/16)`. For `|S| > 0` this is the printed inequality;
at `|S| = 0`, where `1/|S|` is undefined, both sides are `0`. -/
theorem theorem_5_6 {m : ℕ} (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (flows : ℕ → FBVertex m → FBVertex m → ℝ) (hrun : IsFBStarRun R o flows)
    (S : Ranking m → ℝ) (hS : IsSubprofile R S) :
    size S * ((m.choose 2 : ℝ) * size S / 4 - 3 / 16) ≤ ∑ p, S p * (util p o : ℝ) := by sorry

end PropRankAgg
