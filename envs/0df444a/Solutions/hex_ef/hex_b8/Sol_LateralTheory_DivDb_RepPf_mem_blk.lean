-- Prove2me | solution 1 for LateralTheory.DivDb.RepPf.mem_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:49:34.624837+00:00
-- url     : https://prove2.me/submissions/9b78e096-dd4d-43c9-9c39-483e3547f1f0

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.RepPf
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {E : Fin n → Fin n → Mat C N}
namespace LateralTheory.DivDb.RepPf
theorem _root_.solution {i j : Fin n} : i ∈ blk E j ↔ E i j ≠ 0 := by
  classical
  unfold blk
  simp
end LateralTheory.DivDb.RepPf
