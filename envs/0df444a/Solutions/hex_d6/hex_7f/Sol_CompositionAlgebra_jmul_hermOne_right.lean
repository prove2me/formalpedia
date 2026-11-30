-- Prove2me | solution 1 for CompositionAlgebra.jmul_hermOne_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:49:25.999364+00:00
-- url     : https://prove2.me/submissions/d8aa55da-9cc1-4d5c-ad63-fd212c9f2474

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
import Theorems.hex_e1.hex_23.Thm_CompositionAlgebra_jmul_hermOne_left

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
namespace CompositionAlgebra
theorem _root_.solution (A : HermMat ι C) : jmul A hermOne = A := by
  rw [jmul_comm]; exact jmul_hermOne_left A
end CompositionAlgebra
