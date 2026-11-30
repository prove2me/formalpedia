-- Prove2me | solution 1 for Nikodym.LowerBound.homogeneousComponent_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:05:01.227377+00:00
-- url     : https://prove2.me/submissions/9f09a29f-8a6b-4ba2-b813-ceb013890577

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
namespace Nikodym.LowerBound
theorem _root_.solution {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ K)
    (n : ℕ) :
    homogeneousComponent n (∑ i ∈ s, f i) = ∑ i ∈ s, homogeneousComponent n (f i) :=
  map_sum _ _ _
end Nikodym.LowerBound
