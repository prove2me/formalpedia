-- Prove2me | solution 1 for P2M_Nikodym_LowerBound_ker_mk__toLinearMap_b3a7c36b4db6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:35:42.840318+00:00
-- url     : https://prove2.me/submissions/b5fe783a-8223-4ee7-ae43-dfdb93491ccc

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable {A : Type*} [CommRing A] [Algebra K A]
namespace Nikodym.LowerBound
theorem _root_.solution (J : Ideal A) :
    LinearMap.ker (Ideal.Quotient.mkₐ K J).toLinearMap = J.restrictScalars K := by
  ext x
  simp [Ideal.Quotient.eq_zero_iff_mem]
end Nikodym.LowerBound
