-- Prove2me | solution 2 for Formalism.L2.SG.Pf.LsNc5.uMat_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:51:34.258001+00:00
-- url     : https://prove2.me/submissions/1c16cfc7-24a6-4093-850a-f0ee1f135e03

import Mathlib
import Definitions.hex_0d.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolNOfSteps
import Definitions.hex_fa.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MMatEntryMeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped ENNReal
open Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LsNc5
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem solution (v : InfinitePlace X.B.I.F) :
    Continuous fun s : X.B.I.Ginf => uMat (s v) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
