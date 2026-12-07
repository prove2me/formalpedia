-- Prove2me | solution 2 for PositivityTheory.ThKF0.Chr.chi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:13:45.59169+00:00
-- url     : https://prove2.me/submissions/777d2ff4-2a57-44fc-b379-b97ed730fb6a

import Definitions.hex_78.hex_3f.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_ResAdm
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddHaarLeftRightMulAdelicMatricesModule
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_6e.hex_84.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_AdelInt
import Theorems.hex_7b.hex_17.Thm_PositivityTheory_ThKF0_Chr_distrib_eq
import Theorems.hex_85.hex_e8.Thm_GlobalTheory_ModuLR_chi_AF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.DiagForm GlobalTheory.GaugeEx GlobalTheory.ModuLR
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Chr
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKF0.Chr
theorem _root_.solution [IsTotallyReal F] [DecidableEq κ] (M : Matrix κ κ (AF F)) (hM : IsUnit M.det) :
    addEquivAddHaarChar (mulVecCE M hM) = distribHaarChar (AF F) hM.unit :=
  NNReal.coe_injective (by rw [chi_AF, distrib_eq, hM.unit_spec])
end PositivityTheory.ThKF0.Chr
