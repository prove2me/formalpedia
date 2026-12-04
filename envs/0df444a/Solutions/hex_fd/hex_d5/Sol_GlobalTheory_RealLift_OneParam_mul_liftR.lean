-- Prove2me | solution 1 for GlobalTheory.RealLift.OneParam.mul_liftR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:14:39.784958+00:00
-- url     : https://prove2.me/submissions/dc43c86c-0e89-4a36-8944-f7c7ac2e6a68

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_RealLift_OneParam_inf_eq_zero
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.OneParam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.RealLift.OneParam
theorem _root_.solution [IsTotallyReal F] {u : AF F} (hu : evI F u = 0) (r : InfinitePlace F → ℝ) : u * liftR r = 0 := by
  have h1 := inf_eq_zero hu
  refine Prod.ext ?_ ?_
  · change u.1 * (liftR r).1 = 0
    rw [h1, zero_mul]
  · change u.2 * 0 = 0
    exact mul_zero _
end GlobalTheory.RealLift.OneParam
