-- Prove2me | solution 1 for LateralTheory.DivDb.MatrixUnitConstruction.pr_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:50:20.086494+00:00
-- url     : https://prove2.me/submissions/64f1b664-5e1e-41b0-bee7-1cdc305fde50

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_25.hex_40.Def_Development_EtaleCohomology_DivisorCycles_MatUnitsOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.MatrixUnitConstruction
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {A : Subalgebra C (Mat C N)} {p : Fin n → Mat C N}
namespace LateralTheory.DivDb.MatrixUnitConstruction
theorem _root_.solution (hp : Sys p) {i j : Fin n} {x y : Mat C N} (h : Pr A p i j x y) : x ≠ 0 := by
  rintro rfl
  exact hp.2 i (by rw [← h.2.2.2.2.1, zero_mul])
end LateralTheory.DivDb.MatrixUnitConstruction
