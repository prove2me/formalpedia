-- Prove2me | Theorems.hex_18.hex_bc.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_shift_of
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.shift_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:15:39.245291+00:00
-- url     : https://prove2.me/theorems/18bc9af5-a846-59b8-b40b-483075aa20ae
-- title:
--   Rank Two Descent: shift of
-- statement:
--   The Rank Two Descent construction uses the shift of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/WhittakerLieDerivativeLinear.lean#L129-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/WhittakerLieDerivativeLinear.lean#L129-L159

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_a5.hex_80.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerPeriodAddSmulAndNormLe
import Definitions.hex_de.hex_00.Def_Development_AutomorphicArithmetic_WhittakerHecke_HasDerivAtWhittakerPeriodOneParameter
import Definitions.hex_88.hex_34.Def_Development_AutomorphicArithmetic_WhittakerHecke_ArchimedeanConjugateCurveOneParameterSubgroup
import Definitions.hex_49.hex_23.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerCoeffLieDerivUnipotentEqMul
import Definitions.hex_2c.hex_f8.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsSmoothLieActionMemCuspidalTranslates
import Definitions.hex_8f.hex_d0.Def_Development_AutomorphicArithmetic_WhittakerHecke_LieActionPreservesFixedAtPlace
import Definitions.hex_79.hex_02.Def_Development_AutomorphicArithmetic_WhittakerHecke_LieActionPreservesSatakeEigenAtPlace
import Definitions.hex_9d.hex_1e.Def_Development_AutomorphicArithmetic_WhittakerHecke_LieActionPreservesRightInvarianceFiniteAdelic
import Definitions.hex_19.hex_d1.Def_Development_AutomorphicArithmetic_WhittakerHecke_ConjLieElementEmbedRotationEqTrigMatrix
import Definitions.hex_3c.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_WhittakerLieDerivativeLinear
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.TA
open UpperTheory.ConvolutionTheory.R2.G (FS2 nE)
open scoped Classical
noncomputable section
open UpperTheory.ConvolutionTheory.RankTwoDescent.SH

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.shift_of :
    TrAdm → Shift := by sorry
