-- Prove2me | solution 1 for Nikodym.LowerBound.quotDim_homogenization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:37:50.974349+00:00
-- url     : https://prove2.me/submissions/3d98aa05-b3d0-4f98-8d5d-96c881935057

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Theorems.hex_f0.hex_79.Thm_Nikodym_LowerBound_homogenization_ne_top
import Theorems.hex_36.hex_96.Thm_Nikodym_LowerBound_ringKrullDim_quotient_homogenization
import Theorems.hex_c4.hex_33.Thm_Nikodym_LowerBound_coe_quotDim


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime] :
    quotDim (homogenization I) = quotDim I + 1 := by
  have h := ringKrullDim_quotient_homogenization I
  rw [← coe_quotDim _ (homogenization_ne_top I Ideal.IsPrime.ne_top'),
    ← coe_quotDim I Ideal.IsPrime.ne_top'] at h
  exact_mod_cast h
end Nikodym.LowerBound
