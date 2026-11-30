-- Prove2me | solution 1 for Nikodym.LowerBound.eq_top_of_C_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:30:56.07125+00:00
-- url     : https://prove2.me/submissions/75da82c3-9ea4-4249-8c1c-c9fe1eed7025

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial σ K)} {c : K} (hc : c ≠ 0) (h : C c ∈ J) :
    J = ⊤ :=
  J.eq_top_of_isUnit_mem h ((isUnit_map_iff C c).mpr hc.isUnit)
end Nikodym.LowerBound
