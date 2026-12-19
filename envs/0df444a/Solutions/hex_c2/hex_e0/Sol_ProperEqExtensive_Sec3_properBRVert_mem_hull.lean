-- Prove2me | solution 1 for ProperEqExtensive.Sec3.properBRVert_mem_hull
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:41:27.914885+00:00
-- url     : https://prove2.me/submissions/9332ba0f-d428-4120-9f92-8055cc97872d

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem properBRVert_mem_hull' {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (u : κ → ℝ) (ε ε' : ℝ)
    (hεε' : ε ≤ ε') (x : κ → ℝ) (hx : IsEpsProperBRVert V u ε x) :
    x ∈ convexHull ℝ (V : Set (κ → ℝ)) ∧ IsEpsProperBRVert V u ε' x := by
  obtain ⟨w, hpos, hsum, hxw, hord⟩ := hx
  refine ⟨?_, w, hpos, hsum, hxw, fun s hs s' hs' hlt => ?_⟩
  · rw [hxw]
    exact (convex_convexHull ℝ _).sum_mem (fun s hs => (hpos s hs).le) hsum
      (fun s hs => subset_convexHull ℝ _ hs)
  · calc w s ≤ ε * w s' := hord s hs s' hs' hlt
      _ ≤ ε' * w s' := mul_le_mul_of_nonneg_right hεε' (hpos s' hs').le

end ProperEqExtensive.Sec3

open ProperEqExtensive in
theorem solution {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (u : κ → ℝ) (ε ε' : ℝ)
    (hεε' : ε ≤ ε') (x : κ → ℝ) (hx : IsEpsProperBRVert V u ε x) :
    x ∈ convexHull ℝ (V : Set (κ → ℝ)) ∧ IsEpsProperBRVert V u ε' x :=
  ProperEqExtensive.Sec3.properBRVert_mem_hull' V u ε ε' hεε' x hx
