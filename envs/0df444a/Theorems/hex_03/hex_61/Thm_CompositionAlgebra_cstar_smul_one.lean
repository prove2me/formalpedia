-- Prove2me | Theorems.hex_03.hex_61.Thm_CompositionAlgebra_cstar_smul_one
-- name    : CompositionAlgebra.cstar_smul_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:45:23.420588+00:00
-- url     : https://prove2.me/theorems/0361eece-556e-45b5-814f-b070e86468ac
-- title:
--   Composition Algebra: cstar smul one
-- statement:
--   Conversely, every real multiple of the unit is `cstar`-fixed.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L125-L126
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L125-L126

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C]

theorem CompositionAlgebra.cstar_smul_one [Nontrivial C] (r : ℝ) : cstar (r • (1 : C)) = r • (1 : C) := by sorry
