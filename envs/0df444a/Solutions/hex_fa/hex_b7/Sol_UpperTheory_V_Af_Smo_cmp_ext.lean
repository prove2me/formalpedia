-- Prove2me | solution 1 for UpperTheory.V.Af.Smo.cmp_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:36:10.041671+00:00
-- url     : https://prove2.me/submissions/959c93b5-55ca-4d67-b0ab-875741c3950a

import Mathlib
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_65.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_GelfandKazhdanReal
import Definitions.hex_c6.hex_18.Def_GroundTheory_AutomorphicForms_FourierWhittaker
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_8d.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_ExistsCombComb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (whittaker)
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin pLoc sFin sLoc)
open UpperTheory.V.TR (Rinf Lie chart infGL pInf sInf toL lmul oneL invSet CuspSub)
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff Topology
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Smo
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace UpperTheory.V.Af.Smo
theorem _root_.solution {k k' : GL (Fin n) (Af E)} (h : ∀ w, cmp w k = cmp w k') : k = k' := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  refine DFunLike.ext _ _ fun w => ?_
  exact congrArg (fun x : GL (Fin n) (w.adicCompletion E) => x i j) (h w)
end UpperTheory.V.Af.Smo
