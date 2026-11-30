-- Prove2me | Theorems.hex_43.hex_04.Thm_CompositionAlgebra_hermIdem_jmul_self
-- name    : CompositionAlgebra.hermIdem_jmul_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:42.657158+00:00
-- url     : https://prove2.me/theorems/43042ce2-376b-4ccf-b14c-48f351bfe1df
-- title:
--   Composition Algebra: herm Idem jmul self
-- statement:
--   The Composition Algebra construction uses the herm Idem jmul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L285-L296
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L285-L296

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]

theorem CompositionAlgebra.hermIdem_jmul_self (i : ι) : jmul (hermIdem i) (hermIdem (C := C) i) = hermIdem i := by sorry
