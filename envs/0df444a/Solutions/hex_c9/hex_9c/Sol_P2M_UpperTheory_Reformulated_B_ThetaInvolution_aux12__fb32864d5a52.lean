-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux12__fb32864d5a52
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T20:32:42.981234+00:00
-- url     : https://prove2.me/submissions/07ca06c7-21b8-4b3c-9516-fb3ad0732113

import Theorems.hex_c9.hex_80.Thm_P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux8__585eefcbd8c9
import Mathlib
import Definitions.hex_b3.hex_d3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ThetaInvolution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
private theorem UpperTheory.Reformulated.B.ThetaInvolution.thetaAut_mul_self.{u_1} (m : ℕ) (R : Type u_1) [CommRing R] :
    UpperTheory.Reformulated.B.ThetaInvolution.thetaAut m R * UpperTheory.Reformulated.B.ThetaInvolution.thetaAut m R = 1 :=
  MulEquiv.ext (fun g => _root_.P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux8__585eefcbd8c9 g)

set_option autoImplicit false

namespace UpperTheory.Reformulated.B.ThetaInvolution.aux12
theorem _root_.solution.{u_1} :
    ∀ (m : ℕ) (R : Type u_1) [inst : CommRing R] (s t : ℤˣ),
      (if s * t = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.ThetaInvolution.thetaAut m R) =
        (if s = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.ThetaInvolution.thetaAut m R) *
          if t = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.ThetaInvolution.thetaAut m R := by
  intro m R _ s t
  have hn : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
  · simp
  · simp [hn]
  · simp [hn]
  · simp [hn, UpperTheory.Reformulated.B.ThetaInvolution.thetaAut_mul_self]
end UpperTheory.Reformulated.B.ThetaInvolution.aux12
