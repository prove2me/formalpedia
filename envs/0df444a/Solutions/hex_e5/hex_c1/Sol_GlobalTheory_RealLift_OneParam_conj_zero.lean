-- Prove2me | solution 1 for GlobalTheory.RealLift.OneParam.conj_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:38:30.188986+00:00
-- url     : https://prove2.me/submissions/b45567b3-dcf6-4e19-a970-ad2f1a26c101

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines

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
open scoped Matrix
variable {β : Type} [Fintype β] [DecidableEq β] {R S : ℕ}
namespace GlobalTheory.RealLift.OneParam
theorem _root_.solution {C : Matrix β (Ix R S) ℂ} {C' : Matrix (Ix R S) β ℂ} (hR : C * C' = 1) (Y : Mat R S) :
    C * NormedSpace.exp ((0 : ℝ) • Y) * C' = 1 := by
  rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one, hR]
end GlobalTheory.RealLift.OneParam
