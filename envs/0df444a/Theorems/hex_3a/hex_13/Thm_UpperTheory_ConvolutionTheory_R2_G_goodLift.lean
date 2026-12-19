-- Prove2me | Theorems.hex_3a.hex_13.Thm_UpperTheory_ConvolutionTheory_R2_G_goodLift
-- name    : UpperTheory.ConvolutionTheory.R2.G.goodLift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T02:38:24.992338+00:00
-- url     : https://prove2.me/theorems/3a13df33-5ba2-59a3-83d6-a3506ecf7191
-- title:
--   G: good Lift
-- statement:
--   The G construction uses the good Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianProducts/GoodLift.lean#L22-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianProducts/GoodLift.lean#L22-L64

import Definitions.hex_57.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_ExistsRowSec
import Definitions.hex_05.hex_b6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_Expand1
import Definitions.hex_f8.hex_32.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_TransN
import Definitions.hex_5e.hex_88.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_ThetaFourierCoeffZeroAndEqShiftedWhittaker
import Definitions.hex_4d.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_EAddRight
import Definitions.hex_6c.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_LiftCentre
import Definitions.hex_4e.hex_67.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_GoodLift
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_fa.hex_fc.Thm_GlobalTheory_GLq_LabelModel_lift
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_6d.hex_1c.Thm_GlobalTheory_SelObstruction_IsConn_lift
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift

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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.G
open scoped Classical ENNReal nonZeroDivisors

theorem UpperTheory.ConvolutionTheory.R2.G.goodLift :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] (D : Dat F E) (W : Weil D) (M : Meas F) (π : TR.CuspSub F 2), ThetaLiftTrivialOrbitTermsVanish W M π → ∀ f ∈ π.V, ∀ φ ∈ Fock D.δ, Good D (lift W M f.1 φ) := by sorry
