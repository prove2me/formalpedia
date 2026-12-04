-- Prove2me | Theorems.hex_0e.hex_d7.Thm_PositivityTheory_ThKF0_Grow_hasDerivAt_lineFn
-- name    : PositivityTheory.ThKF0.Grow.hasDerivAt_lineFn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:42:36.636155+00:00
-- url     : https://prove2.me/theorems/0ed7237f-e62c-52bf-ab4c-797dd558d6a0
-- title:
--   Grow: has Deriv At line Fn
-- statement:
--   The Grow construction uses the has Deriv At line Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowLine.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowLine.lean#L21-L36

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_b9.hex_83.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem PositivityTheory.ThKF0.Grow.hasDerivAt_lineFn (f : SchwartzMap V ℂ) (A : V) (L : V →L[ℝ] ℝ) (c : ℝ) (p : V) (t : ℝ) :
    HasDerivAt (lineFn f A L c p) (lineD f A L c p t) t := by sorry
