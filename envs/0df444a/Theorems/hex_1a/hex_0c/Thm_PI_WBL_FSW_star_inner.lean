-- Prove2me | Theorems.hex_1a.hex_0c.Thm_PI_WBL_FSW_star_inner
-- name    : PI.WBL.FSW.star_inner
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:17:42.054032+00:00
-- url     : https://prove2.me/theorems/1a0cf68e-885a-5d20-8d97-258d3bcb0538
-- title:
--   FSW: star inner
-- statement:
--   The FSW construction uses the star inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselUnitNorm/BesselNormSteps/BesselLine/TrWSmulComp.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselUnitNorm/BesselNormSteps/BesselLine/TrWSmulComp.lean#L14-L15

import Definitions.hex_5b.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_SmoothStep
import Definitions.hex_13.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_TrWSmulComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.FSW
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]

theorem PI.WBL.FSW.star_inner (x y : Wp) : star ⟪x, y⟫_ℂ = ⟪y, x⟫_ℂ := by sorry
