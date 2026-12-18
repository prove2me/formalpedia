-- Prove2me | Theorems.hex_31.hex_31.Thm_ShapleyFair_lemma_2_6
-- name    : ShapleyFair.lemma_2_6
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:03.358476+00:00
-- url     : https://prove2.me/theorems/3131cdc9-33b4-5754-953a-b1d9fbc9fb5d
-- title:
--   Lemma 2.6 — SVF implies proportionality and welfare approximation
-- statement:
--   For $n\ge1$, every valid instance whose group-welfare maxima are attained, every $\alpha$ and every allocation in the bundle cube, if the allocation is $\alpha$-SVF, then it is $\alpha$-proportional and its social welfare is at least $f(N)/\alpha$.
--
--   Differences from the source:
--   - encoding: the maximum defining group welfare, including the first-arrival empty coalition → a real supremum with f(∅,y) = 0; reason: this is total on all Lean inputs and agrees with the source maximum on the stated instances.
--   - reading: equation (1) writes f(S, y) as a maximum; Section 2 imposes no continuity → HasGroupWelfareMaxima: the defining supremum is attained for every nonempty S and every y in [0,1]^m; reason: the printed max presupposes attainment; continuous valuations (Section 3) satisfy it.
-- source:
--   arXiv:2606.16743v1, Lemma 2.6, p. 7

import Definitions.hex_06.hex_4c.Def_ShapleyFair_ConcaveModel

noncomputable section

open scoped BigOperators

namespace ShapleyFair

/-- Lemma 2.6: SVF implies proportionality and the welfare guarantee. -/
theorem lemma_2_6 {n m : ℕ} (hn : 0 < n) (I : Instance n m)
    (hI : I.Valid) (hmax : HasGroupWelfareMaxima I) (α : ℝ) (x : Allocation n m)
    (hx : IsAllocation x) (hsvf : IsSVF I α x) :
    IsProportional I α x ∧
      ∑ i, I.value i (x i) ≥ coalitionValue I Finset.univ / α := by sorry

end ShapleyFair
