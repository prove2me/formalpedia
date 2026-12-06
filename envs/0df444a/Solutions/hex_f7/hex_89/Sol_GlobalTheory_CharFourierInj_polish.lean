-- Prove2me | solution 1 for GlobalTheory.CharFourierInj.polish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:26:00.353953+00:00
-- url     : https://prove2.me/submissions/b4711295-2a71-43e4-8084-c1f04d8a0796

import Mathlib
import Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_ef.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFourierEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory BoundedContinuousFunction
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CharFourierInj
variable {G A : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [AddCommGroup A]
namespace GlobalTheory.CharFourierInj
theorem _root_.solution : PolishSpace G := by
  letI : UniformSpace G := IsTopologicalAddGroup.rightUniformSpace G
  haveI : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  haveI : CompleteSpace G := IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace
  haveI : (uniformity G).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace G := inferInstance
  infer_instance
end GlobalTheory.CharFourierInj
