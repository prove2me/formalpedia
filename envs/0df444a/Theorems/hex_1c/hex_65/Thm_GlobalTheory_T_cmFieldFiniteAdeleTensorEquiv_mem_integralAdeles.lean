-- Prove2me | Theorems.hex_1c.hex_65.Thm_GlobalTheory_T_cmFieldFiniteAdeleTensorEquiv_mem_integralAdeles
-- name    : GlobalTheory.T.cmFieldFiniteAdeleTensorEquiv_mem_integralAdeles
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:48:00.004994+00:00
-- url     : https://prove2.me/theorems/1c65b3a3-157f-5e7e-8994-5a2ee0ccf831
-- title:
--   T: cm Field Finite Adele Tensor Equiv mem integral Adeles
-- statement:
--   The T construction uses the cm Field Finite Adele Tensor Equiv mem integral Adeles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CmFieldFiniteAdeleTensorEquivMemIntegralAdelesStatement.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CmFieldFiniteAdeleTensorEquivMemIntegralAdelesStatement.lean#L25-L26

import Mathlib
import Definitions.hex_60.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldFiniteAdeleTensorEquivMemIntegralAdeles
import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_ef.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsReductionActionChosenPlaces
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_1c.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RedBasicsPf
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodAtReductionConjugatedUnitaryElement
import Definitions.hex_22.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAddEquivOfCard
import Definitions.hex_f8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSelfDualHermitian
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_0d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WBEqPrimeComap
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_04.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommTensCastRSymmMap
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SurjectiveReductionOntoFiniteLevelGroup
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RestrictedBlockUnipotentSymmetric
import Definitions.hex_ab.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldFiniteAdeleTensorEquivMemIntegralAdelesStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_88.hex_19.Thm_Formalism_FourierDecayAlt_P_Ux1_AL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.AutomorphicEvaluation Formalism.IndefR.principalLevelFrame Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField ReciprocityTheory.Aut Formalism.AUTREP GlobalTheory.Mem.SRe GlobalTheory.LabPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LabPin.instCM
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LabPin.instCM
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cmFieldFiniteAdeleTensorEquiv_mem_integralAdeles : ∀ (D : D7) (hF : D.host.F = maximalRealSubfield D.host.E) (a : ReciprocityTheory.Aut.AL D.host.E), a ∈ ReciprocityTheory.Aut.ALint D.host.E → GlobalTheory.FixedConj.adeleEquiv D hF a ∈ Formalism.L2.Herm.intAf (↥D.host.F) D.host.E := by sorry
