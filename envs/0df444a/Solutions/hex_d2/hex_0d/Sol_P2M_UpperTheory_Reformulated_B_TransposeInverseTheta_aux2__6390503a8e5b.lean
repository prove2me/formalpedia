-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_TransposeInverseTheta_aux2__6390503a8e5b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T21:31:12.193057+00:00
-- url     : https://prove2.me/submissions/fca6b46b-af89-4d7c-b31c-a40ade9f8ec6

import Mathlib
import Definitions.hex_6f.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TransposeInverseTheta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.TransposeInverseTheta.aux2
theorem _root_.solution.{u_1} :
    ∀ {R : Type u_1} [inst : CommRing R] (m : ℕ),
      UpperTheory.Reformulated.B.TransposeInverseTheta.Jmat R m * UpperTheory.Reformulated.B.TransposeInverseTheta.Jmat R m = (1 : Matrix (Fin m) (Fin m) R) := by
  intro R _ m
  ext i j
  simp only [Matrix.mul_apply, UpperTheory.Reformulated.B.TransposeInverseTheta.Jmat, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.rev_rev]
  simp only [eq_comm]
end UpperTheory.Reformulated.B.TransposeInverseTheta.aux2
