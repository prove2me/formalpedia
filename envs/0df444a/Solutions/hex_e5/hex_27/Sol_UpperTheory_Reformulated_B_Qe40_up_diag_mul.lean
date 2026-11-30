-- Prove2me | solution 1 for UpperTheory.Reformulated.B.Qe40.up_diag_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:57.656965+00:00
-- url     : https://prove2.me/submissions/b60dde15-ade8-486b-8f88-26df911fe72e

import Mathlib
import Definitions.hex_c9.hex_51.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpDiagMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Qe40
theorem _root_.solution :
    ∀ {R : Type} [inst : CommRing R] {X Y : UpperTheory.Reformulated.B.Qe40.M4 R},
      UpperTheory.Reformulated.B.Qe40.IsUp X → UpperTheory.Reformulated.B.Qe40.IsUp Y → ∀ (i : Fin (4 : ℕ)), (X * Y) i i = X i i * Y i i := by
  intro R _ X Y hX hY i
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ i) h)
  rcases lt_or_gt_of_ne hk with h | h
  · rw [hX i k h, zero_mul]
  · rw [hY k i h, mul_zero]
end UpperTheory.Reformulated.B.Qe40
