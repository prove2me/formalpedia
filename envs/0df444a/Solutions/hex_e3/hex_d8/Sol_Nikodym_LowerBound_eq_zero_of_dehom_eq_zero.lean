-- Prove2me | solution 1 for Nikodym.LowerBound.eq_zero_of_dehom_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:00:24.639521+00:00
-- url     : https://prove2.me/submissions/37bbd968-c67e-454e-b2e7-29fe3f3d6f1f

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {k : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {m : ℕ} {s : MvPolynomial (Fin (k + 1)) K}
    (hs : s.IsHomogeneous m) (h : dehom s = 0) : s = 0 := by
  rw [← homogenizeTo_dehom hs, h, ← homogenizeToₗ_apply, map_zero]
end Nikodym.LowerBound
