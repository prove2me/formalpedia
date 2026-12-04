-- Prove2me | solution 1 for PositivityTheory.ThKR.Im.of_impl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:48:18.846889+00:00
-- url     : https://prove2.me/submissions/f785780b-8cdd-497f-8405-1425bb5e8e6e

import Mathlib
import Definitions.hex_f4.hex_2c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieF
import Definitions.hex_64.hex_cb.Def_Development_WeilBound_ThetaLifts_Reductions_MetaDef
import Definitions.hex_f7.hex_f0.Def_Development_WeilBound_ThetaLifts_Reductions_RealSmulL2Coe
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9f.hex_db.Thm_PositivityTheory_RL_Up_rhoS_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix Filter Topology Asymptotics
open scoped Real RealInnerProductSpace ContDiff
open PositivityTheory PositivityTheory.ThKR
open GlobalTheory.RealWeil PositivityTheory.RL.Up
variable {l : Type} [Fintype l]
variable [DecidableEq l]
namespace PositivityTheory.ThKR
namespace Im
theorem _root_.solution {s : Matrix (l ⊕ l) (l ⊕ l) ℝ} {U : Sch l →L[ℂ] Sch l}
    (h : PositivityTheory.ThKF.E.Impl (fun w => s *ᵥ w) U.toLinearMap) : Im s U :=
  ⟨h.norm, fun w f => SchwartzMap.ext fun x =>
    (congrFun (h.impl w f (rhoS w f) (funext (rhoS_apply w f))) x).trans (rhoS_apply _ _ _).symm⟩
end Im
end PositivityTheory.ThKR
