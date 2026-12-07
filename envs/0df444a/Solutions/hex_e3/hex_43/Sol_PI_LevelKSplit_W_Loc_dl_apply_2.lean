-- Prove2me | solution 2 for PI.LevelKSplit.W.Loc.dl_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:55:07.312124+00:00
-- url     : https://prove2.me/submissions/8e65e8f1-94d8-4b82-8e74-59c63a20ed8a

import Mathlib
import Definitions.hex_a9.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_MulVecSpanStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.LevelKSplit PI.LevelKSplit.W PI.LevelKSplit.W.Loc
open Submodule
variable {O B : Type} [CommRing O] [CommRing B] [Algebra O B] {n r : ℕ}
theorem solution (c y : Fin n → B) : dl c y = c ⬝ᵥ y := by 
  rfl
