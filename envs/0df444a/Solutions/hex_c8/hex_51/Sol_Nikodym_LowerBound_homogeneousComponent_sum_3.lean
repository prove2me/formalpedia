-- Prove2me | solution 3 for Nikodym.LowerBound.homogeneousComponent_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:22:48.255564+00:00
-- url     : https://prove2.me/submissions/6eb8d5fc-0819-454b-affa-443b3ab75519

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
