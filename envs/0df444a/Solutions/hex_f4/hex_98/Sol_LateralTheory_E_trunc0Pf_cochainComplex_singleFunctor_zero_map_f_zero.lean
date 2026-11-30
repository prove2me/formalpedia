-- Prove2me | solution 1 for LateralTheory.E.trunc0Pf.cochainComplex_singleFunctor_zero_map_f_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:32:13.211374+00:00
-- url     : https://prove2.me/submissions/686162f2-4808-40aa-b6a4-1cb7f29291ef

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
namespace LateralTheory.E.trunc0Pf
theorem _root_.solution {A B : C} (f : A ⟶ B) :
    ((CochainComplex.singleFunctor C 0).map f).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom ≫ f ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).inv :=
  HomologicalComplex.single_map_f_self _ _ f
end LateralTheory.E.trunc0Pf
