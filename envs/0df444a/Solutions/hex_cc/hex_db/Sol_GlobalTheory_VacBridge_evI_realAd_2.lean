-- Prove2me | solution 2 for GlobalTheory.VacBridge.evI_realAd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:31:58.861581+00:00
-- url     : https://prove2.me/submissions/a4cda44c-f528-411a-8688-8fa5a77441b9

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_9a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAtEvIPiInfEq
import Definitions.hex_e1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAtOfPiInf
import Definitions.hex_68.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumEquationsInArchimedeanDarbouxCoordinat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_67.hex_64.Thm_PositivityTheory_RL_Fock_evI_realAd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.VacLn
open GlobalTheory GlobalTheory.VacBridge
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
theorem _root_.solution (r : ℝ) : evI F (realAd F r) = algebraMap ℝ _ r := by
  first
  | exact (PositivityTheory.RL.Fock.evI_realAd r)
  | (intros; exact (PositivityTheory.RL.Fock.evI_realAd r))
  | (apply PositivityTheory.RL.Fock.evI_realAd <;> first | assumption | infer_instance)
