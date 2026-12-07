-- Prove2me | solution 1 for GlobalTheory.PairLift.haar_of_is
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:19:54.238908+00:00
-- url     : https://prove2.me/submissions/2a5891d2-0965-461e-8159-4080866d1ac2

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_0e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpOfOrder
import Definitions.hex_ea.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitaryStatement
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockInUnitarySStatement
import Definitions.hex_5d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaRuleExchangePairMembersStatement
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_16.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelConjugateTransferStatement
import Definitions.hex_76.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorFrameChangeSameCartanStatement
import Definitions.hex_bd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianAdjointLawsStandardCharacterStatement
import Definitions.hex_d2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNegatedSpaceDiscreteSeriesModelTransportStatement
import Definitions.hex_b7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsConjWeilDatumExchangedPairStatement
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsConjAdjointPullbackBijectionStatement
import Definitions.hex_c7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaIntertwinerAdjointIsRealThetaIntertwineStatement
import Definitions.hex_3c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerTowerLiftsVanishOnFockStatement
import Definitions.hex_99.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerTowerLiftsVanishOfVanishOnFockStatement
import Definitions.hex_0e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftsCuspidalOfLowerTowerLiftsVanishStatement
import Definitions.hex_a2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairThetaLiftFactorsThroughIntertwinerStatement
import Definitions.hex_c7.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsAddBlockArrowStatement
import Definitions.hex_79.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsRemoveBlockArrowStatement
import Definitions.hex_d9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsColumnArrowsStatement
import Definitions.hex_61.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsLastRowArrowsStatement
import Definitions.hex_52.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspAlongOfPairLifts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PairLift
variable {D : D7} {θ : InfFam D}
variable {ψ : AddChar (AF D.host.F) ℂ} {ε : Bool} {S T : Node D}
namespace GlobalTheory.PairLift
theorem _root_.solution {N : Node D} {m : N.MeasDat} {df : Prop} {K : Subgroup (GL (Fin N.V.rank) (Lev.EAf D))}
    (h : m.Is df K) : m.ν.IsHaarMeasure ∧ IsFundamentalDomain (GQ N.V) m.fd m.ν := by
  by_cases hd : df
  · exact ⟨(h.1 hd).1.1, (h.1 hd).2⟩
  · exact ⟨(h.2 hd).1.1, (h.2 hd).2⟩
end GlobalTheory.PairLift
