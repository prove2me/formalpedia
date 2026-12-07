-- Prove2me | solution 2 for PositivityTheory.ThKG.Tow.Levi.hf_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:11.118477+00:00
-- url     : https://prove2.me/submissions/71a448ec-f48a-4723-8766-f0a1cbe428cc

import Mathlib
import Definitions.hex_30.hex_41.Def_Development_WeilBound_ThetaLifts_TowerModels_ExistsRefl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.ThKG.Tow.Levi
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
variable {M θ : Matrix n n ℂ}
omit [DecidableEq n]
theorem solution (x y : n → ℂ) : hf M x y = x ⬝ᵥ M *ᵥ star y := by 
  rfl
