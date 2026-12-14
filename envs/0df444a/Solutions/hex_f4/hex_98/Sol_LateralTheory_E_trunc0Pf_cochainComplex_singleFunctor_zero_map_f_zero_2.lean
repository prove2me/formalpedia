-- Prove2me | solution 2 for LateralTheory.E.trunc0Pf.cochainComplex_singleFunctor_zero_map_f_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:37.832829+00:00
-- url     : https://prove2.me/submissions/ef652cf9-c053-4576-821b-03b6dce97f21

import Mathlib
import Definitions.hex_a5.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_stupidPf
import Definitions.hex_ce.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_CochainComplexSingleFunctorZeroMapFZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits ZeroObject
open LateralTheory LateralTheory.E LateralTheory.E.trunc0Pf
variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
theorem solution {A B : C} (f : A ⟶ B) :
    ((CochainComplex.singleFunctor C 0).map f).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom ≫ f ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).inv := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold CochainComplex.singleFunctor; try unfold map; try unfold HomologicalComplex.singleObjXSelf; first | rfl | simp_all | ring | omega | grind | aesop)
