-- Prove2me | Theorems.hex_43.hex_41.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_coefPer
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.coefPer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:19:15.765973+00:00
-- url     : https://prove2.me/theorems/4341949a-370d-57a1-954d-a22f496b3331
-- title:
--   Rank Two Descent: coef Per
-- statement:
--   The Rank Two Descent construction uses the coef Per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/CoefPer.lean#L14-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/CoefPer.lean#L14-L45

import Definitions.hex_fe.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_QuadraticFormRationalPoints
import Definitions.hex_c6.hex_49.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_ContInfPart
import Definitions.hex_34.hex_5e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_Fub3
import Definitions.hex_97.hex_12.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_SwapInt
import Definitions.hex_7b.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_PerContAlt
import Definitions.hex_3c.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_ContinuousEntry
import Definitions.hex_36.hex_28.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CoefPer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff
open scoped Classical
open UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Cp

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.coefPer :
    DecE → Maj → OrbS → MomKill → OrbFn → CoefPer := by sorry
