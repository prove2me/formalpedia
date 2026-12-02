-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.oneEndpoint_reflectAt_of_bridge_of_hit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:25:50.994692+00:00
-- url     : https://prove2.me/submissions/2fe46f13-ffd4-4d0b-bc11-e696716cf715

import Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Theorems.hex_56.hex_fb.Thm_SquareMaximality_ClosedWalk_oneEndpoint_reflectAt

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n σ : ℕ} {γ : OneWord n} {k : ℤ}
    (hσ : σ ≤ n) (hbridge : IsBridge γ) (hhit : onePosition γ σ = k) :
    oneEndpoint (reflectAt σ γ) = 2 * k := by
  rw [oneEndpoint_reflectAt γ hσ, hhit, hbridge]
  ring
end SquareMaximality.ClosedWalk
