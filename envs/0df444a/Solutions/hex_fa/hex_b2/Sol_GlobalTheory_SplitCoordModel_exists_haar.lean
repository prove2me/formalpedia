-- Prove2me | solution 1 for GlobalTheory.SplitCoordModel.exists_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:09:34.396719+00:00
-- url     : https://prove2.me/submissions/2300c49c-2268-4eea-a9d8-b15a4ee0d9a9

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_99.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMulConjSelf
import Definitions.hex_b7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerModelIsometryHalfLatticeVolumeOneStatement
import Definitions.hex_b5.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfIpEqZero
import Definitions.hex_63.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentBaseFunctionIdentityStatement
import Definitions.hex_64.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPlaceModelLinear
import Definitions.hex_95.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSchwartzBruhatHalfIffPullbackMatrix
import Definitions.hex_db.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerModelCoordinatesBijOnAndWeilLinear
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitCoordModel
variable {D : D7}
namespace GlobalTheory.SplitCoordModel
theorem _root_.solution (v : FinPl D) : ∃ ν : Measure (Fv D.host.F v), ν.IsAddHaarMeasure := by
  letI := GlobalTheory.LocalData.complRel v
  haveI := GlobalTheory.LocalData.isLocalField v
  haveI : BorelSpace (Fv D.host.F v) := ⟨rfl⟩
  exact ⟨MeasureTheory.Measure.addHaar, inferInstance⟩
end GlobalTheory.SplitCoordModel
