-- Prove2me | solution 1 for Nikodym.LowerBound.comap_dehom_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:21:10.84013+00:00
-- url     : https://prove2.me/submissions/31d6d2d7-8c16-4565-b3ea-b7c2451e001a

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Theorems.hex_21.hex_57.Thm_Nikodym_LowerBound_homogenization_le_comap
import Theorems.hex_b9.hex_95.Thm_Nikodym_LowerBound_homogenizeTo_mem_homogenization
import Theorems.hex_e9.hex_de.Thm_Nikodym_LowerBound_ker_dehom

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) :
    I.comap dehom = homogenization I ⊔ Ideal.span {X 0 - 1} := by
  apply le_antisymm
  · intro G hG
    rw [Ideal.mem_comap] at hG
    have h1 : homogenizeTo (dehom G).totalDegree (dehom G) ∈ homogenization I :=
      homogenizeTo_mem_homogenization I hG
    have h2 : G - homogenizeTo (dehom G).totalDegree (dehom G) ∈ Ideal.span {X 0 - 1} := by
      rw [← ker_dehom, RingHom.mem_ker, map_sub, dehom_homogenizeTo, sub_self]
    have := Submodule.add_mem_sup h1 h2
    rwa [add_sub_cancel] at this
  · refine sup_le (homogenization_le_comap I) ?_
    rw [← ker_dehom]
    intro G hG
    rw [RingHom.mem_ker] at hG
    rw [Ideal.mem_comap, hG]
    exact I.zero_mem
end Nikodym.LowerBound
