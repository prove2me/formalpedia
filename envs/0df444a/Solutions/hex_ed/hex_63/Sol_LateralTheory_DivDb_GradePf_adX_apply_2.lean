-- Prove2me | solution 2 for LateralTheory.DivDb.GradePf.adX_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:55:09.629353+00:00
-- url     : https://prove2.me/submissions/9b84c85d-af4e-401e-9227-11a75286e1df

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_8e.hex_3e.Def_Development_EtaleCohomology_DivisorCycles_GradePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.GradePf
variable {C : Type} [Field C] {N n : ℕ}
theorem solution (X Y : Mat C N) : adX X Y = X * Y - Y * X := by 
  rfl
