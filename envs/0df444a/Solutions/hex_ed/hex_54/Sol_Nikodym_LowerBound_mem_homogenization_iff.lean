-- Prove2me | solution 1 for Nikodym.LowerBound.mem_homogenization_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:52:57.26536+00:00
-- url     : https://prove2.me/submissions/7ddb4988-a260-47d2-aa43-8a610c9c420f

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Theorems.hex_aa.hex_3f.Thm_Nikodym_LowerBound_dehom_mem_of_mem_homogenization

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
variable {I}
namespace Nikodym.LowerBound
theorem _root_.solution {t : ℕ} {G : MvPolynomial (Fin (d + 1)) K} (hG : G.IsHomogeneous t)
    (I : Ideal (MvPolynomial (Fin d) K)) : G ∈ homogenization I ↔ dehom G ∈ I :=
  ⟨dehom_mem_of_mem_homogenization I, fun h ↦
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨t, hG⟩ (Ideal.mem_comap.mpr h)⟩
end Nikodym.LowerBound
