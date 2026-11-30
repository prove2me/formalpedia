-- Prove2me | Theorems.hex_10.hex_04.Thm_CompositionAlgebra_CompEmb_finrank_range
-- name    : CompositionAlgebra.CompEmb.finrank_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:23:16.15375+00:00
-- url     : https://prove2.me/theorems/1004cc95-7370-56b3-93bd-cec46a62c831
-- title:
--   Comp Emb: finrank range
-- statement:
--   The range of an embedding has the dimension of its source.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Classification.lean#L127-L129
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Classification.lean#L127-L129

import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
set_option autoImplicit true
set_option linter.style.longLine false
open scoped Quaternion
open CompositionAlgebra
universe u v w
open CompositionAlgebra.CompEmb
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C] [Nontrivial C]
variable {D : Type v} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D]
omit [Nontrivial C]

theorem CompositionAlgebra.CompEmb.finrank_range (f : CompEmb D C) :
    Module.finrank ℝ (LinearMap.range f.toLinearMap) = Module.finrank ℝ D := by sorry
