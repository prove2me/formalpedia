-- Prove2me | solution 1 for LateralTheory.DivDb.RepPf.T_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:49:35.979947+00:00
-- url     : https://prove2.me/submissions/94b55db1-3002-40d6-bf2d-9de03e4b309a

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
theorem _root_.solution (w : Fin N → C) (a : Mat C N) (x : Fin N) (j : Fin n) :
    (T E w * rmat p E a) x j = ((∑ i, coef p E a i j • E i (bb E i)) *ᵥ w) x := by
  simp [T, rmat, Matrix.mul_apply, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, mul_comm]
end LateralTheory.DivDb.RepPf
