-- Prove2me | solution 1 for HeilmanPropeller.case_k4_strict
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T03:51:38.663253+00:00
-- url     : https://prove2.me/submissions/3f6e3ac2-68d7-4a6a-858c-6de5c9914116

import Mathlib
import Definitions.hex_46.hex_44.Def_GaussianPropeller
import Definitions.hex_0a.hex_25.Def_OAI_Probability_GaussianPropeller_Dual
import Definitions.hex_b0.hex_a6.Def_PropK4Split00
import Definitions.hex_d1.hex_56.Def_PropK4Split01
import Definitions.hex_c0.hex_6e.Def_PropK4Split02
import Definitions.hex_90.hex_f5.Def_PropK4Split03
import Definitions.hex_44.hex_bd.Def_PropK4Split04
import Definitions.hex_5a.hex_dd.Def_PropK4Split05
import Definitions.hex_43.hex_d1.Def_PropK4Split06
import Definitions.hex_e0.hex_9b.Def_PropK4Split07

open MeasureTheory ProbabilityTheory OAI.GaussianPropeller
open OAI.GaussianPropeller.Reduction
open scoped RealInnerProductSpace ENNReal

theorem solution (A : Fin 4 → Set (Space 3)) (hA : IsPartition A)
    (hpos : ∀ i, 0 < gaussian 3 (A i))
    (hcrit : ∀ i, A i =ᵐ[gaussian 3] OAI.GaussianPropeller.Reduction.closedCell (fun j => centroid (A j)) i)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A j))) = 3) :
    value A < 9 / (8 * Real.pi) :=
  HeilmanPropeller.case_k4_strict A hA hpos hcrit hspan
