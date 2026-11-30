-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_DenseAlg__pow_intertwine_b363930e5ab3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:51:09.122123+00:00
-- url     : https://prove2.me/submissions/30dda24f-00c9-4b0f-a39d-23cc631d2451

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ba.hex_6c.Def_Development_EtaleCohomology_DivisorCycles_DenseAlg2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DenseAlg₂
open LateralTheory.DivDb
variable {C : Type} [Field C]
namespace LateralTheory.DivDb.DenseAlg₂
theorem _root_.solution {N n : ℕ} (y : Mat C N) (z : Mat C n) (T : Matrix (Fin N) (Fin n) C)
    (h : y * T = T * z) : ∀ k : ℕ, y ^ k * T = T * z ^ k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, solution y z T h k,
      Matrix.mul_assoc]
end LateralTheory.DivDb.DenseAlg₂
