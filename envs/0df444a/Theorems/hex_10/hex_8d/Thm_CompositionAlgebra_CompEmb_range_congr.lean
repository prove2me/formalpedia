-- Prove2me | Theorems.hex_10.hex_8d.Thm_CompositionAlgebra_CompEmb_range_congr
-- name    : CompositionAlgebra.CompEmb.range_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:23:19.738164+00:00
-- url     : https://prove2.me/theorems/108dfa77-9de0-5638-b69b-5332b022202a
-- title:
--   Comp Emb: range congr
-- statement:
--   Renaming the source does not move the range.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Classification.lean#L155-L162
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Classification.lean#L155-L162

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
variable {E : Type w} [NonAssocRing E] [Module ℝ E] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
  [CompositionAlgebra E]
omit [Nontrivial C]

theorem CompositionAlgebra.CompEmb.range_congr (e : E ≃ₗ[ℝ] D) (he : IsCompIso e) (f : CompEmb D C) :
    LinearMap.range (f.congr e he).toLinearMap = LinearMap.range f.toLinearMap := by sorry
