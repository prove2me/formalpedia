-- Prove2me | Theorems.hex_2f.hex_8c.Thm_UpperTheory_ConvolutionTheory_C_occursIff
-- name    : UpperTheory.ConvolutionTheory.C.occursIff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:00:40.798982+00:00
-- url     : https://prove2.me/theorems/2f8c9ab5-479f-536e-8c17-bce355024823
-- title:
--   C: occurs Iff
-- statement:
--   The C construction uses the occurs Iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/OccursIff.lean#L7-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/OccursIff.lean#L7-L34

import Definitions.hex_6a.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
import Definitions.hex_1f.hex_95.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_RhoLoc
import Definitions.hex_f8.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OccursIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C

theorem UpperTheory.ConvolutionTheory.C.occursIff :
    UpperTheory.ConvolutionTheory.C.OccursIff := by sorry
