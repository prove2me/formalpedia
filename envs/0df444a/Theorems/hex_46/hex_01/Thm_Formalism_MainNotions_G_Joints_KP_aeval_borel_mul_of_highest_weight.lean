-- Prove2me | Theorems.hex_46.hex_01.Thm_Formalism_MainNotions_G_Joints_KP_aeval_borel_mul_of_highest_weight
-- name    : Formalism.MainNotions.G.Joints.KP.aeval_borel_mul_of_highest_weight
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:45:34.013052+00:00
-- url     : https://prove2.me/theorems/4601817c-9346-5305-978f-516915bae693
-- title:
--   KP: aeval borel mul of highest weight
-- statement:
--   The KP construction uses the aeval borel mul of highest weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/InitialMinorTransposeMemHighestWeight.lean#L1149-L1184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/InitialMinorTransposeMemHighestWeight.lean#L1149-L1184

import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_40.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorLatticeScaling
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_47.hex_ba.Def_Formalism_GrowthSums_FactorialBaseGrowth_Coarse
import Definitions.hex_14.hex_ae.Def_Formalism_GrowthSums_FactorialBaseGrowth_Harmonic
import Definitions.hex_7a.hex_64.Def_Formalism_GrowthSums_FactorialBaseGrowth_LogCoef
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_e7.hex_c7.Def_Lemmata_MiscLemmasE_Imports
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.KP
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.GradedWeylDivisibility

theorem Formalism.MainNotions.G.Joints.KP.aeval_borel_mul_of_highest_weight {R B : Type} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B] [Algebra R B] (r : ℕ)
    (ν : Fin (r + 1) → ℕ) (P : MvPolynomial (Fin (r + 1) × Fin (r + 1)) R)
    (h : io R (r + 1) P ∈ HB R r (ν 0) (fun i => ν i.succ))
    (b g : Matrix (Fin (r + 1)) (Fin (r + 1)) B) (hb : ∀ i j, i < j → b i j = 0) (hd : ∀ i, b i i ≠ 0)
    (hg : g.det ≠ 0) :
    aeval (fun x : Fin (r + 1) × Fin (r + 1) => (b * g) x.1 x.2) P =
      (∏ i, b i i ^ ν i) * aeval (fun x : Fin (r + 1) × Fin (r + 1) => g x.1 x.2) P := by sorry
