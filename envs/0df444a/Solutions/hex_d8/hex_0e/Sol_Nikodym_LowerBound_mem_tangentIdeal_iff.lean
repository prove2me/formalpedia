-- Prove2me | solution 1 for Nikodym.LowerBound.mem_tangentIdeal_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:15:43.900576+00:00
-- url     : https://prove2.me/submissions/2560b89b-0fd8-43ab-9ed3-c263093a5caf

import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Theorems.hex_71.hex_8f.Thm_Nikodym_LowerBound_mem_tangentIdeal_of_isHomogeneous
import Theorems.hex_ec.hex_f1.Thm_Nikodym_LowerBound_homogeneousComponent_mem_of_mem_tangentIdeal

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
variable {I}
variable (I)
namespace Nikodym.LowerBound
theorem _root_.solution {n : ℕ} {F : MvPolynomial (Fin d) K} (hF : F.IsHomogeneous n) :
    F ∈ tangentIdeal I ↔ F ∈ I ⊔ idealOfVars (Fin d) K ^ (n + 1) := by
  refine ⟨fun h ↦ ?_, mem_tangentIdeal_of_isHomogeneous hF⟩
  have := homogeneousComponent_mem_of_mem_tangentIdeal h n
  rwa [homogeneousComponent_eq_self hF] at this
end Nikodym.LowerBound
