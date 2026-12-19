-- Prove2me | Theorems.hex_12.hex_3f.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_rank1
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.rank1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:18:03.935737+00:00
-- url     : https://prove2.me/theorems/123f0549-92a3-588d-9148-e343cf9b6d10
-- title:
--   Rank Two Descent: rank1
-- statement:
--   The Rank Two Descent construction uses the rank1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/RatGl.lean#L35-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/RatGl.lean#L35-L154

import Definitions.hex_7f.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ThetaLiftEqAnisotropicPart
import Definitions.hex_57.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_ExistsRowSec
import Definitions.hex_3c.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_ContinuousEntry
import Definitions.hex_25.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_RowCosets
import Definitions.hex_f7.hex_20.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_Iwa
import Definitions.hex_31.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousQuaternaryQuadraticForm
import Definitions.hex_9c.hex_31.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ContinuousPrN
import Definitions.hex_ac.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_MeasurableAl
import Definitions.hex_c1.hex_a5.Def_Development_AutomorphicArithmetic_UnipotentInvariants_IntegralTsumRowSectionEqZeroOfConstantTermEqZero
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicArithmetic_UnipotentInvariants_ExistsEquivRowSelectionUnitsIsotropicVectors
import Definitions.hex_94.hex_dc.Def_Development_AutomorphicArithmetic_UnipotentInvariants_ExistsUnipotentInvariantSetUniqueRowScaling
import Definitions.hex_3c.hex_b5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_RatGl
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical ENNReal

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.rank1 :
    DecE → Maj → Orb1 → Rank1 := by sorry
