-- Prove2me | solution 1 for WeilConjectures.Etale.isIso_higherShriekBaseChange_of_locallyProjective_of_closedPoint
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:44:01.505149+00:00
-- url     : https://prove2.me/submissions/e9fb14b2-4f91-468c-b834-fb1feadf3626

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Theorems.hex_95.hex_73.Thm_WeilConjectures_Etale_isIso_higherDirectImageBaseChange_of_locallyProjective_of_closedPoint
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isIso_higherShriekBaseChange_of_locallyProjective_of_closedPoint`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Base change at a closed point for compactly supported direct images -/
theorem _root_.solution
    (K L : Type) [fieldK : Field K] [perfectK : PerfectField K] [fieldL : Field L]
    [perfectL : PerfectField L]
    {S P P' U U' : Scheme.{0}} (j : U ⟶ P) [openJ : IsOpenImmersion j]
    (fbar : P ⟶ S) [qcF : QuasiCompact fbar] [qsF : QuasiSeparated fbar]
    (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective K fbar)
    (g : Spec (.of L) ⟶ S) [closedG : IsClosedImmersion g]
    {f' : P' ⟶ Spec (.of L)} {g' : P' ⟶ P} (h : IsPullback g' f' fbar g)
    (j' : U' ⟶ P') [openJ' : IsOpenImmersion j'] {u' : U' ⟶ U} (hJ : IsPullback u' j' j g')
    (F : SmallEtaleAbelianSheaf U) {n : ℕ} (hn : 0 < n) (hF : n • 𝟙 F = 0) (q : ℕ) :
    IsIso (higherDirectImageBaseChange h q ((shriek j).obj F) ≫
      (higherDirectImage f' q).map ((shriekCartesianIso j g' u' j' hJ).hom.app F)) := by
  have hG : HenselPair.IsTorsionSheaf ((shriek j).obj F) := by
    refine LambdaInj.isTorsionSheaf_of_nsmul_id hn ?_
    rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_nsmul, hF,
      CategoryTheory.Functor.map_zero]
  have isoBC : IsIso (higherDirectImageBaseChange h q ((shriek j).obj F)) :=
    isIso_higherDirectImageBaseChange_of_locallyProjective_of_closedPoint K L fbar hproj g h _ hG q
  infer_instance

end WeilConjectures.Etale
end

end
