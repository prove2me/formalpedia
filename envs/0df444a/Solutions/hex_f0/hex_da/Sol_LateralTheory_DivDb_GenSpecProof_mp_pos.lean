-- Prove2me | solution 1 for LateralTheory.DivDb.GenSpecProof.mp_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:53:18.608193+00:00
-- url     : https://prove2.me/submissions/107c4b4c-98e3-4103-a163-75ed2ddd5624

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ab.hex_d1.Def_Development_EtaleCohomology_DivisorCycles_GenSpecProof
import Theorems.hex_1b.hex_4b.Thm_LateralTheory_DivDb_GenSpecProof_mem_periodic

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
theorem _root_.solution (π : Equiv.Perm (Fin n)) (k : Fin n) : 0 < Function.minimalPeriod π k :=
  Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodic π k)
end LateralTheory.DivDb.GenSpecProof
