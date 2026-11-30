-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.cotMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:09:50.566351+00:00
-- url     : https://prove2.me/submissions/2d23056f-38f9-4092-befe-80445b5f6937

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_81.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExtTensor
import Definitions.hex_25.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcTors
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_1b.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegular
import Definitions.hex_6a.hex_20.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValAtSpecMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.Num.FamEx
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
variable {R T W : Type} [CommRing R] [CommGroup T] [AddCommGroup W] [Module R W]
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution (A : Subalgebra R (T → R)) (a : A) (f : augIdeal A) (h : f.1 = a - algebraMap R A (a.1 1)) :
    cotMap A a = (augIdeal A).toCotangent f := by
  unfold cotMap
  exact congrArg (augIdeal A).toCotangent (Subtype.ext h.symm)
end PositivityTheory.Xgn.TestGroupPoint
