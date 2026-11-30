-- Prove2me | Theorems.hex_47.hex_1d.Thm_CompositionAlgebra_CompEmb_toEquiv_isCompIso
-- name    : CompositionAlgebra.CompEmb.toEquiv_isCompIso
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:23:23.016892+00:00
-- url     : https://prove2.me/theorems/471d97de-8f32-503c-8b3d-3d34e1353b36
-- title:
--   Comp Emb: to Equiv is Comp Iso
-- statement:
--   The Comp Emb construction uses the to Equiv is Comp Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Classification.lean#L176-L180
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Classification.lean#L176-L180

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

theorem CompositionAlgebra.CompEmb.toEquiv_isCompIso (f : CompEmb D C) (h : LinearMap.range f.toLinearMap = ⊤) :
    IsCompIso (f.toEquiv h) := by sorry
