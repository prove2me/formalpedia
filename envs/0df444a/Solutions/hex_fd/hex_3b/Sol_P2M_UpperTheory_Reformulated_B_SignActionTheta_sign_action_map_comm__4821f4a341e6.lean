-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_SignActionTheta_sign_action_map_comm__4821f4a341e6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T21:17:23.883157+00:00
-- url     : https://prove2.me/submissions/b1bd5eb1-5f75-4084-a38f-0ee8362c32c4

import Mathlib
import Definitions.hex_b9.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
private theorem UpperTheory.Reformulated.B.SignActionTheta.map_theta {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : GL (Fin m) R) :
    Matrix.GeneralLinearGroup.map f (UpperTheory.Reformulated.B.SignActionTheta.theta g) =
      UpperTheory.Reformulated.B.SignActionTheta.theta (Matrix.GeneralLinearGroup.map f g) := by
  have hJ : Matrix.GeneralLinearGroup.map f (UpperTheory.Reformulated.B.SignActionTheta.Jgl R m) = UpperTheory.Reformulated.B.SignActionTheta.Jgl S m := by
    ext i j
    change f (UpperTheory.Reformulated.B.SignActionTheta.Jmat R m i j) = UpperTheory.Reformulated.B.SignActionTheta.Jmat S m i j
    unfold UpperTheory.Reformulated.B.SignActionTheta.Jmat
    split_ifs <;> simp
  have hT : Matrix.GeneralLinearGroup.map f (UpperTheory.Reformulated.B.SignActionTheta.trInv g) =
      UpperTheory.Reformulated.B.SignActionTheta.trInv (Matrix.GeneralLinearGroup.map f g) := by
    ext i j
    rfl
  unfold UpperTheory.Reformulated.B.SignActionTheta.theta
  rw [map_mul, map_mul, hJ, hT]
end

set_option autoImplicit false

namespace UpperTheory.Reformulated.B.SignActionTheta.sign_action_map_comm
theorem _root_.solution.{u_1, u_2} :
    ∀ {m : ℕ} {R : Type u_1} {S : Type u_2} [inst : CommRing R] [inst_1 : CommRing S] (f : R →+* S) (s : ℤˣ),
      (Matrix.GeneralLinearGroup.map f).comp
          (MulEquiv.toMonoidHom ((UpperTheory.Reformulated.B.SignActionTheta.sgnAct m R : ℤˣ → MulAut (GL (Fin m) R)) s)) =
        (MulEquiv.toMonoidHom
              ((UpperTheory.Reformulated.B.SignActionTheta.sgnAct m S : ℤˣ → MulAut (GL (Fin m) S)) ((MonoidHom.id ℤˣ : ℤˣ → ℤˣ) s))).comp
          (Matrix.GeneralLinearGroup.map f) := by
  intro m R S _ _ f s
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or s with rfl | rfl
  · ext1 g
    simp
  · have h1 : UpperTheory.Reformulated.B.SignActionTheta.sgnAct m R (-1) = UpperTheory.Reformulated.B.SignActionTheta.thetaAut m R :=
      if_neg (t := (1 : MulAut (GL (Fin m) R))) hne
    have h2 : UpperTheory.Reformulated.B.SignActionTheta.sgnAct m S (-1) = UpperTheory.Reformulated.B.SignActionTheta.thetaAut m S :=
      if_neg (t := (1 : MulAut (GL (Fin m) S))) hne
    rw [MonoidHom.id_apply, h1, h2]
    refine MonoidHom.ext fun g => ?_
    exact UpperTheory.Reformulated.B.SignActionTheta.map_theta f g
end UpperTheory.Reformulated.B.SignActionTheta.sign_action_map_comm
