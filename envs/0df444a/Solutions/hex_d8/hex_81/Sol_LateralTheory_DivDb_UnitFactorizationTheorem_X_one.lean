-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.X_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:14:01.857849+00:00
-- url     : https://prove2.me/submissions/027725c7-635e-42ef-a6d3-36079382e189

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_27.hex_37.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_zT_Bk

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
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N} {r : Fin n}
namespace LateralTheory.DivDb.UnitFactorizationTheorem
theorem _root_.solution (hE : MUnits A p E) : X E r 1 = zT p (Bk E r) := by
  rw [zT_Bk]
  simp [X, Matrix.one_apply, ite_smul, hE.2.1]
end LateralTheory.DivDb.UnitFactorizationTheorem
