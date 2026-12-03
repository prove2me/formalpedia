-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux5__1c0ae7ab9f89
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T20:28:47.182612+00:00
-- url     : https://prove2.me/submissions/be3d9d6e-1055-4666-a58c-2e2d0489a61b

import Mathlib
import Definitions.hex_b3.hex_d3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ThetaInvolution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.ThetaInvolution.aux5
theorem _root_.solution.{u_1} :
    ∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] {R : Type u_1} [inst_2 : CommRing R] (g : GL n R),
      (↑g : Matrix n n R).transpose * (↑g⁻¹ : Matrix n n R).transpose = (1 : Matrix n n R) := by
  intro n _ _ R _ g
  rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one]
end UpperTheory.Reformulated.B.ThetaInvolution.aux5
