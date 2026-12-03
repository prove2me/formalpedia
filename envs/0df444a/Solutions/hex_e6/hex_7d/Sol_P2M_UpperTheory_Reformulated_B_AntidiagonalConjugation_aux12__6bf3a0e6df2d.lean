-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux12__6bf3a0e6df2d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T21:32:57.834152+00:00
-- url     : https://prove2.me/submissions/caf91b7c-a5eb-4946-af93-02906b0c504f

import Theorems.hex_2f.hex_15.Thm_P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux8__d1964d7aaa4e
import Mathlib
import Definitions.hex_a5.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalConjugation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.AntidiagonalConjugation.aux12
theorem _root_.solution.{u_1} :
    ∀ (m : ℕ) (R : Type u_1) [inst : CommRing R] (s t : ℤˣ),
      (if s * t = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.AntidiagonalConjugation.thetaAut m R) =
        (if s = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.AntidiagonalConjugation.thetaAut m R) *
          if t = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.AntidiagonalConjugation.thetaAut m R := by
  intro m R _ s t
  have hsq : UpperTheory.Reformulated.B.AntidiagonalConjugation.thetaAut m R * UpperTheory.Reformulated.B.AntidiagonalConjugation.thetaAut m R = 1 :=
    MulEquiv.ext fun g => _root_.P2M_UpperTheory_Reformulated_B_AntidiagonalConjugation_aux8__d1964d7aaa4e g
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp [hne, hsq]
end UpperTheory.Reformulated.B.AntidiagonalConjugation.aux12
