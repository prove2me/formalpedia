-- Prove2me | solution 1 for dist_nearestInFinset_eq_zero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:03:38.92354+00:00
-- url     : https://prove2.me/submissions/be7f9068-d5d2-4e3a-986b-21e0b91c0c76

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Theorems.hex_00.hex_fb.Thm_dist_nearestInFinset_le

set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution (t : Finset A) (ht : t.Nonempty) (x : A) (hx : x ∈ t) :
    dist x (nearestInFinset t ht x) = 0 :=
  le_antisymm (by simpa only [dist_self] using dist_nearestInFinset_le t ht x x hx) dist_nonneg
