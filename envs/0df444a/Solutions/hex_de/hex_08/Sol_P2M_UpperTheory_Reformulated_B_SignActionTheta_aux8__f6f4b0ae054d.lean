-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_SignActionTheta_aux8__f6f4b0ae054d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T21:19:19.153374+00:00
-- url     : https://prove2.me/submissions/a7ce6330-13e4-45ad-b053-7a4580393e72

import Theorems.hex_76.hex_8b.Thm_P2M_UpperTheory_Reformulated_B_SignActionTheta_aux2__de22bf54ba86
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
private theorem UpperTheory.Reformulated.B.SignActionTheta.J_mul_J {m : ℕ} {R : Type*} [CommRing R] :
    UpperTheory.Reformulated.B.SignActionTheta.Jgl R m * UpperTheory.Reformulated.B.SignActionTheta.Jgl R m = 1 :=
  Units.ext (_root_.P2M_UpperTheory_Reformulated_B_SignActionTheta_aux2__de22bf54ba86 m)
private theorem UpperTheory.Reformulated.B.SignActionTheta.trInv_mul {n : Type} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (g h : GL n R) :
    UpperTheory.Reformulated.B.SignActionTheta.trInv (g * h) = UpperTheory.Reformulated.B.SignActionTheta.trInv g * UpperTheory.Reformulated.B.SignActionTheta.trInv h := by
  apply Units.ext
  change (↑(g * h)⁻¹ : Matrix n n R).transpose =
    (↑g⁻¹ : Matrix n n R).transpose * (↑h⁻¹ : Matrix n n R).transpose
  rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
private theorem UpperTheory.Reformulated.B.SignActionTheta.trInv_trInv {n : Type} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (g : GL n R) : UpperTheory.Reformulated.B.SignActionTheta.trInv (UpperTheory.Reformulated.B.SignActionTheta.trInv g) = g :=
  Units.ext (Matrix.transpose_transpose (↑g : Matrix n n R))
private theorem UpperTheory.Reformulated.B.SignActionTheta.trInv_J {m : ℕ} {R : Type*} [CommRing R] :
    UpperTheory.Reformulated.B.SignActionTheta.trInv (UpperTheory.Reformulated.B.SignActionTheta.Jgl R m) = UpperTheory.Reformulated.B.SignActionTheta.Jgl R m := by
  apply Units.ext
  change (UpperTheory.Reformulated.B.SignActionTheta.Jmat R m).transpose = UpperTheory.Reformulated.B.SignActionTheta.Jmat R m
  ext i j
  simp only [Matrix.transpose_apply, UpperTheory.Reformulated.B.SignActionTheta.Jmat]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl <;> rw [h, Fin.rev_rev]
end

set_option autoImplicit false

namespace UpperTheory.Reformulated.B.SignActionTheta.aux8
theorem _root_.solution.{u_1} :
    ∀ {m : ℕ} {R : Type u_1} [inst : CommRing R] (g : GL (Fin m) R), UpperTheory.Reformulated.B.SignActionTheta.theta (UpperTheory.Reformulated.B.SignActionTheta.theta g) = g := by
  intro m R _ g
  unfold UpperTheory.Reformulated.B.SignActionTheta.theta
  rw [UpperTheory.Reformulated.B.SignActionTheta.trInv_mul, UpperTheory.Reformulated.B.SignActionTheta.trInv_mul, UpperTheory.Reformulated.B.SignActionTheta.trInv_trInv,
    UpperTheory.Reformulated.B.SignActionTheta.trInv_J]
  simp only [← mul_assoc]
  rw [UpperTheory.Reformulated.B.SignActionTheta.J_mul_J, one_mul, mul_assoc, UpperTheory.Reformulated.B.SignActionTheta.J_mul_J, mul_one]
end UpperTheory.Reformulated.B.SignActionTheta.aux8
