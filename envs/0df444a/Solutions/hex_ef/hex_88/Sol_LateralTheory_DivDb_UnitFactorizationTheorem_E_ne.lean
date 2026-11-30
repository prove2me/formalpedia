-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.E_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:07:46.737219+00:00
-- url     : https://prove2.me/submissions/91fb935c-1987-4a41-92d6-bd3860c369bf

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
theorem _root_.solution (hE : MUnits A p E) {i j k : Fin n} (h1 : E i j ≠ 0) (h2 : E j k ≠ 0) : E i k ≠ 0 :=
  (hE.2.2.2.2.1 i j k h1 h2).2
end LateralTheory.DivDb.UnitFactorizationTheorem
