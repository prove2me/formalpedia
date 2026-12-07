-- Prove2me | Theorems.hex_35.hex_41.Thm_UpperTheory_ConvolutionTheory_G2_finP
-- name    : UpperTheory.ConvolutionTheory.G2.finP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:46.554925+00:00
-- url     : https://prove2.me/theorems/354145e8-09e4-564b-b89b-643cff7ecf52
-- title:
--   G2: fin P
-- statement:
--   The G2 construction uses the fin P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/WeightRankUnits/TsupportUnit2.lean#L44-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/WeightRankUnits/TsupportUnit2.lean#L44-L63

import Definitions.hex_9a.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_DeltaProdAlt
import Definitions.hex_d0.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_NormCount
import Definitions.hex_ed.hex_0c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_PolFin
import Definitions.hex_c7.hex_07.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_OrbZero
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_ca.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_TsupportUnit2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.ConvolutionTheory.G2.finP :
    UpperTheory.ConvolutionTheory.G2.FinP := by sorry
