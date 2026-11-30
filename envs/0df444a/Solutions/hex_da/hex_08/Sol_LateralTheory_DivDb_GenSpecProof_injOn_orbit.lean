-- Prove2me | solution 1 for LateralTheory.DivDb.GenSpecProof.injOn_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:50:41.312351+00:00
-- url     : https://prove2.me/submissions/47d668a9-1540-40fb-aa7c-4b9c6096b8bf

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ab.hex_d1.Def_Development_EtaleCohomology_DivisorCycles_GenSpecProof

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
    Set.InjOn (fun s => (π^[s]) k) ↑(range (Function.minimalPeriod π k)) := by
  intro a ha b hb h
  exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using ha) (by simpa using hb) h
end LateralTheory.DivDb.GenSpecProof
