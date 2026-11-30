-- Prove2me | solution 1 for Nikodym.LowerBound.smul_eq_sum_conductorCoord_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:23:00.842319+00:00
-- url     : https://prove2.me/submissions/08af6232-0a09-4e26-9faa-8d1f3600b7f6

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Theorems.hex_5d.hex_51.Thm_Nikodym_LowerBound_coe_eq_sum_repr_span_smul

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R] {ι : Type*} [Fintype ι]
  {r : ι → R} (hli : LinearIndependent S r) {c : S}
  (hc : ∀ x : R, c • x ∈ Submodule.span S (Set.range r))
namespace Nikodym.LowerBound
theorem _root_.solution (x : R) :
    c • x = ∑ i, conductorCoord hli hc x i • r i :=
  coe_eq_sum_repr_span_smul hli ⟨c • x, hc x⟩
end Nikodym.LowerBound
