-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.closed_sdiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:14:15.178138+00:00
-- url     : https://prove2.me/submissions/61c71a68-774d-4610-8890-b59317af5f47

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnitFactorizationTheorem
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N}
namespace LateralTheory.DivDb.UnitFactorizationTheorem
theorem _root_.solution {T T' : Finset (Fin n)} (h : Closed E T) (h' : Closed E T') : Closed E (T \ T') :=
  fun i j hij => by simp only [Finset.mem_sdiff, h i j hij, h' i j hij]
end LateralTheory.DivDb.UnitFactorizationTheorem
