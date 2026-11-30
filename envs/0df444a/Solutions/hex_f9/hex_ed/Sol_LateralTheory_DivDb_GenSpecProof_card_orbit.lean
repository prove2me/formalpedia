-- Prove2me | solution 1 for LateralTheory.DivDb.GenSpecProof.card_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:56:17.933983+00:00
-- url     : https://prove2.me/submissions/b56bab12-3298-41b3-bcd4-1b39fd8822eb

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ab.hex_d1.Def_Development_EtaleCohomology_DivisorCycles_GenSpecProof
import Theorems.hex_e6.hex_64.Thm_LateralTheory_DivDb_GenSpecProof_orbit_eq
import Theorems.hex_da.hex_08.Thm_LateralTheory_DivDb_GenSpecProof_injOn_orbit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.GenSpecProof
open LateralTheory.DivDb Finset
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.GenSpecProof
theorem _root_.solution (π : Equiv.Perm (Fin n)) (k : Fin n) :
    (univ.filter (fun m => π.SameCycle k m)).card = Function.minimalPeriod π k := by
  rw [orbit_eq, card_image_of_injOn (injOn_orbit π k), card_range]
end LateralTheory.DivDb.GenSpecProof
