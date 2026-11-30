-- Prove2me | solution 1 for CompositionAlgebra.diag_eq_smul_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:48:20.64382+00:00
-- url     : https://prove2.me/submissions/6684ff01-35fb-4876-9b9e-2d25c9299613

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
import Theorems.hex_ce.hex_01.Thm_CompositionAlgebra_eq_smul_one_of_cstar_eq_self
import Theorems.hex_72.hex_d9.Thm_CompositionAlgebra_IsCompIso_symm


set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {ι : Type v} {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]
namespace CompositionAlgebra
theorem _root_.solution (A : HermMat ι C) (i : ι) :
    (A : Matrix ι ι C) i i = ip ((A : Matrix ι ι C) i i) 1 • (1 : C) :=
  eq_smul_one_of_cstar_eq_self (A.2 i i).symm
end CompositionAlgebra
