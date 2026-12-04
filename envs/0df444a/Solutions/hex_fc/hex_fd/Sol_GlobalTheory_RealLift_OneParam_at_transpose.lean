-- Prove2me | solution 1 for GlobalTheory.RealLift.OneParam.at_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:35:29.293342+00:00
-- url     : https://prove2.me/submissions/c79f3e88-a71c-4ceb-8a28-f851ea66cd0d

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {β : Type} [Fintype β] [DecidableEq β]
namespace GlobalTheory.RealLift.OneParam
theorem _root_.solution {X : Matrix β β (AE F E)} (hX : At (evI F) X) : At (evI F) Xᵀ :=
  fun u hu => by rw [← Matrix.transpose_smul, hX u hu, Matrix.transpose_zero]
end GlobalTheory.RealLift.OneParam
