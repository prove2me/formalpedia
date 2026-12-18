-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_5_2_search_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:15:12.775768+00:00
-- url     : https://prove2.me/submissions/d6d263da-4364-4e79-a29a-21a0cc06cfde

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Theorems.hex_99.hex_5d.Thm_CarbonPricingTraffic_lemma_4_1
import Theorems.hex_8f.hex_ca.Thm_CarbonPricingTraffic_beckmann_convex_potential
import Theorems.hex_11.hex_4a.Thm_CarbonPricingTraffic_equilibrium_edge_loads_unique

namespace CarbonPricingTraffic.I52

open PANetwork

theorem main (N : PANetwork) (hN : N.WellFormed) (B q : ℝ)
    (hq : IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B} q) (t : ℝ) (ht : 0 ≤ t)
    (x : N.PFlow) (hx : x ∈ N.WEq hN t) :
    (N.Gx x ≤ B → q ≤ t) ∧ (B < N.Gx x → t < q) := by
  refine ⟨fun hG => hq.2 ⟨ht, x, hx, hG⟩, fun hG => ?_⟩
  obtain ⟨⟨hq0, y, hy, hGy⟩, _⟩ := hq
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hlt | heq
  · have := (lemma_4_1 (N.toInst hN) N.tau _ (beckmann_convex_potential N hN) N.pathExt
      (fun ip => List.sum_nonneg (by
        intro a ha
        obtain ⟨e, _, rfl⟩ := List.mem_map.1 ha
        exact hN.2.2.2.2.2.1 e)) q t hq0 hlt y x hy hx).1
    change N.Gx x ≤ N.Gx y at this
    linarith
  · subst heq
    have := (equilibrium_edge_loads_unique N hN q hq0 x y hx hy).2
    linarith

end CarbonPricingTraffic.I52

open CarbonPricingTraffic in
theorem solution (N : PANetwork) (hN : N.WellFormed) (B q : ℝ)
    (hq : IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B} q) (t : ℝ) (ht : 0 ≤ t)
    (x : N.PFlow) (hx : x ∈ N.WEq hN t) :
    (N.Gx x ≤ B → q ≤ t) ∧ (B < N.Gx x → t < q) :=
  CarbonPricingTraffic.I52.main N hN B q hq t ht x hx
