-- Prove2me | Theorems.hex_42.hex_6f.Thm_PI_WBL_Cv_BeC_gN_rpow_le
-- name    : PI.WBL.Cv.BeC.gN_rpow_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:06:33.827131+00:00
-- url     : https://prove2.me/theorems/426f38fa-bca8-5e97-a166-1688f2ac448c
-- title:
--   Be C: g N rpow le
-- statement:
--   The Be C construction uses the g N rpow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/NonnegNormSums/IntegrandCont.lean#L52-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/NonnegNormSums/IntegrandCont.lean#L52-L66

import Definitions.hex_6d.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_SumNonnegNorms
import Definitions.hex_7c.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvMeas
import Definitions.hex_76.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KfinOfMemLowKSub
import Definitions.hex_b4.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_IntegrandCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv PI.WBL.Cv.BeC
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.Cv
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]

theorem PI.WBL.Cv.BeC.gN_rpow_le {a : ℝ} (ha : 1 ≤ a) {P Q R : Mx k r} (hP : 0 < Formalism.FourierDecayAlt.B.gN P) (hQ : 0 < Formalism.FourierDecayAlt.B.gN Q)
    (hR : 0 < Formalism.FourierDecayAlt.B.gN R) (hle : Formalism.FourierDecayAlt.B.gN R ≤ Formalism.FourierDecayAlt.B.gN P * Formalism.FourierDecayAlt.B.gN Q) :
    Formalism.FourierDecayAlt.B.gN Q ^ (1 - a) ≤ Formalism.FourierDecayAlt.B.gN P ^ (a - 1) * Formalism.FourierDecayAlt.B.gN R ^ (1 - a) := by sorry
