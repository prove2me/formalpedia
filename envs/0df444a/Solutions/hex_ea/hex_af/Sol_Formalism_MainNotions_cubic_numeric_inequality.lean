-- Prove2me | solution 1 for Formalism.MainNotions.cubic_numeric_inequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:10:37.544001+00:00
-- url     : https://prove2.me/submissions/93017c25-beb3-483a-bcc3-ef7a05328a8e

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.S NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions
theorem _root_.solution (N q t M : ℝ) (hN : 0 ≤ N) (hq : 1 ≤ q) (ht : N + 5 ≤ t) (hM : N + 2 * q * t ≤ M) :
    120 * N * q ^ 2 ≤ 2 * M ^ 3 + t + 3 := by
  have ht5 : (5 : ℝ) ≤ t := by linarith
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have hq2 : (0 : ℝ) ≤ q ^ 2 := sq_nonneg q
  have hNt : N ≤ t := by linarith
  have s1 : 120 * N * q ^ 2 ≤ 120 * t * q ^ 2 := by nlinarith
  have h25 : (25 : ℝ) ≤ t ^ 2 := by nlinarith
  have ht3 : 25 * t ≤ t ^ 3 := by nlinarith
  have s2 : 120 * t * q ^ 2 ≤ 16 * t ^ 3 * q ^ 2 := by nlinarith
  have hq3 : q ^ 2 ≤ q ^ 3 := by nlinarith
  have ht3' : (0 : ℝ) ≤ t ^ 3 := by positivity
  have s3 : 16 * t ^ 3 * q ^ 2 ≤ 16 * t ^ 3 * q ^ 3 := by nlinarith
  have hqt : 0 ≤ 2 * q * t := by nlinarith
  have hM0 : 2 * q * t ≤ M := by linarith
  have s4 : (2 * q * t) ^ 3 ≤ M ^ 3 := by
    first
    | exact pow_le_pow_left hqt hM0 3
    | exact pow_le_pow_left₀ hqt hM0 3
  have s5 : 16 * t ^ 3 * q ^ 3 = 2 * (2 * q * t) ^ 3 := by ring
  nlinarith
end Formalism.MainNotions
