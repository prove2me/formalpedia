-- Prove2me | solution 2 for Nikodym.LowerBound.homogeneousComponent_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:20:32.225728+00:00
-- url     : https://prove2.me/submissions/718e630c-a3e2-4a02-b76a-d78ed57d8c94

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
theorem solution {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ K)
    (n : ℕ) :
    homogeneousComponent n (∑ i ∈ s, f i) = ∑ i ∈ s, homogeneousComponent n (f i) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
