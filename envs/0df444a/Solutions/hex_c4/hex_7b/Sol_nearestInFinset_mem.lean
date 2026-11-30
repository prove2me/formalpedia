-- Prove2me | solution 1 for nearestInFinset_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:03:36.645196+00:00
-- url     : https://prove2.me/submissions/09963d8d-55a0-4152-8a3c-5fe85bafac2f

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining

set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution (t : Finset A) (ht : t.Nonempty) (x : A) :
    nearestInFinset t ht x ∈ t := by
  unfold nearestInFinset
  exact (Classical.choose_spec (Finset.exists_mem_eq_inf' ht (fun y => dist x y))).1
