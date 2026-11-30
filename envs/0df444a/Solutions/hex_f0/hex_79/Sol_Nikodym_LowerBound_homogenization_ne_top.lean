-- Prove2me | solution 1 for Nikodym.LowerBound.homogenization_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:59:31.455954+00:00
-- url     : https://prove2.me/submissions/6e0204e5-21e0-430d-b8fd-3f6e18e59edf

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Theorems.hex_74.hex_0d.Thm_Nikodym_LowerBound_map_dehom_homogenization

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
variable {I}
variable (I)
namespace Nikodym.LowerBound
theorem _root_.solution (hI : I ≠ ⊤) : homogenization I ≠ ⊤ := by
  intro h
  apply hI
  rw [← map_dehom_homogenization I, h, Ideal.map_top]
end Nikodym.LowerBound
