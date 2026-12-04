-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AvgFree.HD.mulE_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:07:09.189321+00:00
-- url     : https://prove2.me/submissions/8841af5a-54fe-414e-9325-61828c9fa233

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_22.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_PseudoMetrizableAEf
import Definitions.hex_3d.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalScalingMeasureByUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.HD
open PI.IwaMeasEx.MH GlobalTheory.CompanionTheory.SW
variable {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
namespace GlobalTheory.CompanionTheory.AvgFree.HD
theorem _root_.solution (u : Bˣ) (x : B) : mulE u x = (u : B) * x := rfl
end GlobalTheory.CompanionTheory.AvgFree.HD
