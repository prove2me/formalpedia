-- Prove2me | solution 1 for MixedCloning.Optimal.hook_content
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:09.780703+00:00
-- url     : https://prove2.me/submissions/27c7d1d9-23f0-43e9-9bfa-b2782a9e2bde

import Theorems.hex_d5.hex_19.Thm_MixedCloning_Optimal_schurModule_finrank
import Theorems.hex_43.hex_36.Thm_MixedCloning_Optimal_hook_content_formula

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
attribute [local instance] Classical.propDecidable Classical.decEq

open MixedCloning.Optimal in
theorem solution (d : ℕ) (L : YoungDiagram) (hL : height L ≤ d) :
    Module.finrank ℂ (schurModule L d) = schurCount L d ∧
    (schurCount L d : ℝ) = ∏ c ∈ L.cells, ((d : ℝ) + (content c : ℝ)) / hook L c :=
  ⟨schurModule_finrank L d, hook_content_formula d L hL⟩
