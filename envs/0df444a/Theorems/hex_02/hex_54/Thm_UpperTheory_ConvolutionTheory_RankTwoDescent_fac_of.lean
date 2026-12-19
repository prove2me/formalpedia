-- Prove2me | Theorems.hex_02.hex_54.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_fac_of
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.fac_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T01:59:59.228967+00:00
-- url     : https://prove2.me/theorems/02544bf3-34eb-504c-bba7-910795bc180a
-- title:
--   Rank Two Descent: fac of
-- statement:
--   The Rank Two Descent construction uses the fac of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/FacOf.lean#L64-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/FacOf.lean#L64-L142

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_a0.hex_72.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegralMaxCompactEqCircleAverage
import Definitions.hex_bb.hex_1e.Def_Development_AutomorphicArithmetic_WhittakerHecke_CongruenceSubgroupVolumePos
import Definitions.hex_4b.hex_5b.Def_Development_AutomorphicArithmetic_WhittakerHecke_FiniteIdeleCongruenceVolumePos
import Definitions.hex_1c.hex_9c.Def_Development_AutomorphicArithmetic_WhittakerHecke_LseriesSummableSqCoeffOfFourLtRe
import Definitions.hex_8d.hex_9b.Def_Development_AutomorphicArithmetic_WhittakerHecke_LseriesTwistedCoeffEqTsumCoprimeOfSummable
import Definitions.hex_2c.hex_84.Def_Development_AutomorphicArithmetic_WhittakerHecke_ZetaIntegralEqZeroOfMemMaximalCompactNotMemLevel
import Definitions.hex_86.hex_49.Def_Development_AutomorphicArithmetic_WhittakerHecke_ZetaIntegralEqLseriesMulGammaMulEvalOfMemLevel
import Definitions.hex_ae.hex_87.Def_Development_AutomorphicArithmetic_WhittakerHecke_TwistedZetaIntegralAtCompactEqAtRotation
import Definitions.hex_20.hex_09.Def_Development_AutomorphicArithmetic_WhittakerHecke_HasSumTwistedZetaIntegralDirichletSeries
import Definitions.hex_f6.hex_2e.Def_Development_AutomorphicArithmetic_WhittakerHecke_MeasurableAndBoundedTwistedZetaIntegralRotation
import Definitions.hex_cd.hex_72.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsWhittakerHeckeEigenvaluesAndCoeffEqConvolu
import Definitions.hex_73.hex_23.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_FacOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row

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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.fac_of :
    Fac := by sorry
