-- Prove2me | solution 2 for QEC.Coding.HighDimensionalExpander.SphericalHecke.upperRightResidueZero_iff_reduction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:09:59.054832+00:00
-- url     : https://prove2.me/submissions/fc7db18b-75ed-47c5-bec7-77615d96e299

import Definitions.hex_c4.hex_2f.Def_QEC_Coding_HighDimensionalExpander_Hecke_CartanDecomposition
import Definitions.hex_84.hex_43.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_FiniteGrassmannian
import Definitions.hex_f6.hex_0d.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_LocalLinkReduction
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.SphericalHecke
open scoped MatrixGroups
open QEC.Coding.HighDimensionalExpander.FiniteGeometry
theorem solution
    (k : Type*) [Field k] (d r : ℕ)
    (g : GL (Fin d) (IntegerRing k)) :
    UpperRightResidueZero k d r g ↔
      ∀ i j : Fin d, i.val < r → r ≤ j.val →
        powerSeriesReductionGL k d g i j = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
