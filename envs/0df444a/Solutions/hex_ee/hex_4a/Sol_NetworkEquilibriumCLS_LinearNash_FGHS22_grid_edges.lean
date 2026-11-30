-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.grid_edges
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:39:22.623494+00:00
-- url     : https://prove2.me/submissions/7b093a3a-59f1-413a-8ad2-6571b25409ad

import Mathlib
import Definitions.hex_1c.hex_1a.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Grid

open NetworkEquilibriumCLS.LinearNash.FGHS22

theorem solution (D : ℤ → ℤ → Corner) (i j : ℤ) (t : ℝ) :
    ((gridSq D i j).f 1 t = (gridSq D (i + 1) j).f 0 t ∧
      (gridSq D i j).fx 1 t = (gridSq D (i + 1) j).fx 0 t ∧
      (gridSq D i j).fy 1 t = (gridSq D (i + 1) j).fy 0 t) ∧
    ((gridSq D i j).f t 1 = (gridSq D i (j + 1)).f t 0 ∧
      (gridSq D i j).fx t 1 = (gridSq D i (j + 1)).fx t 0 ∧
      (gridSq D i j).fy t 1 = (gridSq D i (j + 1)).fy t 0) := by
  have e : i + 1 + 0 = i + 1 := by ring
  have e' : j + 1 + 0 = j + 1 := by ring
  simp only [gridSq, Sq.f, Sq.fx, Sq.fy, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> ring
