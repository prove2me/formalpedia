-- Prove2me | Theorems.hex_1b.hex_e1.Thm_CompositionAlgebra_hermOff_injective
-- name    : CompositionAlgebra.hermOff_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:48:38.772749+00:00
-- url     : https://prove2.me/theorems/1be171e5-6f37-4737-8721-df594f8ec5e8
-- title:
--   Composition Algebra: herm Off injective
-- statement:
--   The off-diagonal elements at a fixed pair are pairwise distinct, so the block `V_{ij}` really
--   carries a copy of `C`.  This is the only non-degeneracy fact proved about `HermMat`: no basis and
--   no dimension count is constructed anywhere in this file.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L349-L353
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L349-L353

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]

theorem CompositionAlgebra.hermOff_injective {i j : ι} (hij : i ≠ j) :
    Function.Injective (fun x : C => (hermOff hij x : HermMat ι C)) := by sorry
