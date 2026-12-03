-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux12__c386ec2a5c7d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T21:38:10.345812+00:00
-- url     : https://prove2.me/submissions/be7db4ac-4b2c-4d94-90b4-2b227e2c13ae

import Theorems.hex_90.hex_fc.Thm_P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux8__fddc8fff3c2c
import Mathlib
import Definitions.hex_cb.hex_c3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
private theorem UpperTheory.Reformulated.B.AntidiagonalTranspose.thetaAut_sq.{u_1} (m : ℕ) (R : Type u_1) [CommRing R] :
    UpperTheory.Reformulated.B.AntidiagonalTranspose.thetaAut m R * UpperTheory.Reformulated.B.AntidiagonalTranspose.thetaAut m R = 1 := by
  ext1 g
  exact _root_.P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux8__fddc8fff3c2c g

set_option autoImplicit false

namespace UpperTheory.Reformulated.B.AntidiagonalTranspose.aux12
theorem _root_.solution.{u_1} :
    ∀ (m : ℕ) (R : Type u_1) [inst : CommRing R] (s t : ℤˣ),
      (if s * t = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.AntidiagonalTranspose.thetaAut m R) =
        (if s = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.AntidiagonalTranspose.thetaAut m R) *
          if t = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.AntidiagonalTranspose.thetaAut m R := by
  intro m R _ s t
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
  · simp
  · simp
  · simp
  · simp [UpperTheory.Reformulated.B.AntidiagonalTranspose.thetaAut_sq]
end UpperTheory.Reformulated.B.AntidiagonalTranspose.aux12
