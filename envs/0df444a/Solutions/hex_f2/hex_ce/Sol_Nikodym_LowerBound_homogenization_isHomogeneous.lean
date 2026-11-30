-- Prove2me | solution 1 for Nikodym.LowerBound.homogenization_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:37:13.447057+00:00
-- url     : https://prove2.me/submissions/dde6cd89-9f5f-458d-8c6b-b7c1a2332e19

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
namespace Nikodym.LowerBound
theorem _root_.solution :
    (homogenization I).IsHomogeneous (homogeneousSubmodule (Fin (d + 1)) K) :=
  HomogeneousIdeal.isHomogeneous _
end Nikodym.LowerBound
