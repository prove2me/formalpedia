-- Prove2me | solution 1 for Formalism.MainNotions.N.KLift.leftId_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:46:12.069968+00:00
-- url     : https://prove2.me/submissions/2b149548-b309-4266-ab29-f31e8f1710d9

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_12.hex_2e.Def_Formalism_AdmissibleDesigns_FiniteClassesLocalEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLift
open Formalism.MainNotions.N.KHf Formalism.WeaklyAdmissibleFiltrations Formalism.NG Module
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
variable {D : D7} (i : D.nd.Loc)
  (Dd : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
namespace Formalism.MainNotions.N.KLift
theorem _root_.solution [Module.Finite (D.nd.O i) Dd.R'] (x : Dd.R') : Module.Finite (D.nd.O i) (K.LeftId (D.nd.O i) x) := by
  let S : Submodule (D.nd.O i) Dd.R' := (Submodule.span Dd.R' ({x} : Set Dd.R')).restrictScalars (D.nd.O i)
  haveI : Module.Finite (D.nd.O i) S := Module.IsNoetherian.finite (D.nd.O i) S
  let f : S ≃ₗ[D.nd.O i] K.LeftId (D.nd.O i) x :=
    { toFun := fun a => K.lmk (D.nd.O i) x a.1 a.2
      invFun := fun p => ⟨K.lv (D.nd.O i) x p, K.lv_mem (D.nd.O i) x p⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Module.Finite.equiv f
end Formalism.MainNotions.N.KLift
