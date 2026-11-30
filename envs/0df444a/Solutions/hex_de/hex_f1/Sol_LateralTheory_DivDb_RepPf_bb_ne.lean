-- Prove2me | solution 1 for LateralTheory.DivDb.RepPf.bb_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:53:50.120966+00:00
-- url     : https://prove2.me/submissions/bc2bc6e5-78c6-4a57-906f-3613c9c4130b

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr
import Theorems.hex_13.hex_58.Thm_LateralTheory_DivDb_RepPf_bb_spec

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
theorem _root_.solution {R : Subalgebra C (Mat C N)} (hp : Sys p) (hM : MUnits R p E) (j : Fin n) :
    E j (bb E j) ≠ 0 := hM.2.2.2.1 _ _ (bb_spec hp hM j).2
end LateralTheory.DivDb.RepPf
