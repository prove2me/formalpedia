-- Prove2me | solution 1 for PositivityTheory.ThKF.W.infPart2_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:21:22.617985+00:00
-- url     : https://prove2.me/submissions/5f48d794-e39c-473d-af7b-c19a3eaf51bc

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_bb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableOfRapidDecay
import Definitions.hex_cc.hex_ec.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ArchimedeanUnitIdempotentSmulMixedSpaceVecPairAs
import Theorems.hex_58.hex_4a.Thm_PositivityTheory_ThKF_W_infPart_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix ENNReal Classical
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.W
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKF.W
theorem _root_.solution (w w' : (κ → AdeleRing (𝓞 F) F) × (κ → AdeleRing (𝓞 F) F)) :
    infPart2 (w + w') = infPart2 w + infPart2 w' := by
  exact Prod.ext (infPart_add _ _) (infPart_add _ _)
end PositivityTheory.ThKF.W
