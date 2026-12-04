-- Prove2me | Theorems.hex_04.hex_68.Thm_PositivityTheory_ThKR_dif_mul
-- name    : PositivityTheory.ThKR.dif_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:48:42.669753+00:00
-- url     : https://prove2.me/theorems/0468abba-e1e8-521a-b7e6-16cc19e6a454
-- title:
--   Th KR: dif mul
-- statement:
--   The Th KR construction uses the dif mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L245-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/RealSmulL2Coe.lean#L245-L263

import Mathlib
import Definitions.hex_f4.hex_2c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieF
import Definitions.hex_64.hex_cb.Def_Development_WeilBound_ThetaLifts_Reductions_MetaDef
import Definitions.hex_f7.hex_f0.Def_Development_WeilBound_ThetaLifts_Reductions_RealSmulL2Coe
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

theorem PositivityTheory.ThKR.dif_mul {U U' : ℝ → Sch l →L[ℂ] Sch l} {Q Q' : Sch l →L[ℂ] Sch l} (U0 : U 0 = 1) (U0' : U' 0 = 1) {C : ℝ}
    (hC : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ f, ‖schwartzToL2 l (U t f)‖ ≤ C * ‖schwartzToL2 l f‖)
    (h : ∀ f, HasDerivAt (fun t => schwartzToL2 l (U t f)) (schwartzToL2 l (Q f)) 0)
    (h' : ∀ f, HasDerivAt (fun t => schwartzToL2 l (U' t f)) (schwartzToL2 l (Q' f)) 0) (f : Sch l) :
    HasDerivAt (fun t => schwartzToL2 l ((U t * U' t) f)) (schwartzToL2 l ((Q + Q') f)) 0 := by sorry
