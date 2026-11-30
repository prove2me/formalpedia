-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.ge_of_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:42:08.735225+00:00
-- url     : https://prove2.me/submissions/3918915d-7ebd-4fb3-9a41-2af70da1032b

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.IndAr
theorem _root_.solution {δ : ℝ} {u y : C} (hu : V.v u = 0) (h : V.Ge δ (y * u)) : V.Ge δ y := by
  unfold VF.Ge at *
  rwa [AddValuation.map_mul, hu, add_zero] at h
end Formalism.L2.FormalSeriesBounds.IndAr
