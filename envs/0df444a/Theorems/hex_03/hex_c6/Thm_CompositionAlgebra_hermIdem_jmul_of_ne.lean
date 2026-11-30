-- Prove2me | Theorems.hex_03.hex_c6.Thm_CompositionAlgebra_hermIdem_jmul_of_ne
-- name    : CompositionAlgebra.hermIdem_jmul_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:46:37.505501+00:00
-- url     : https://prove2.me/theorems/03c63726-176f-535c-b89f-a7a99e9d3fb1
-- title:
--   Composition Algebra: herm Idem jmul of ne
-- statement:
--   The Composition Algebra construction uses the herm Idem jmul of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L298-L318
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L298-L318

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]

theorem CompositionAlgebra.hermIdem_jmul_of_ne {i j : ι} (hij : i ≠ j) :
    jmul (hermIdem i) (hermIdem (C := C) j) = 0 := by sorry
