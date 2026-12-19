-- Prove2me | Theorems.hex_02.hex_9b.Thm_UpperTheory_ConvolutionTheory_T_inertData
-- name    : UpperTheory.ConvolutionTheory.T.inertData
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T03:06:52.95416+00:00
-- url     : https://prove2.me/theorems/029bdb03-ad9b-5447-9400-b1abbccac75f
-- title:
--   T: inert Data
-- statement:
--   The T construction uses the inert Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/InertData.lean#L48-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/InertData.lean#L48-L108

import Mathlib
import Definitions.hex_57.hex_83.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_SplitStable
import Definitions.hex_12.hex_76.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_Places
import Definitions.hex_04.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_HoweType
import Definitions.hex_fd.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_AtDown
import Definitions.hex_ff.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_SbInv
import Definitions.hex_08.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ValuationNatCastLeOne
import Definitions.hex_9f.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_InertData
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain ValuativeRel Filter
open GroundTheory.Automorphic GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.L1 UpperTheory.ConvolutionTheory.Loc GlobalTheory.SplitWeil
open Formalism.BasicNotions GlobalTheory.PRep GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets Formalism.L2.Host UpperTheory.V.Published UpperTheory.CBC
open scoped ComplexConjugate

theorem UpperTheory.ConvolutionTheory.T.inertData :
    UpperTheory.ConvolutionTheory.T.InertData := by sorry
