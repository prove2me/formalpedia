-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux8__585eefcbd8c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T20:31:17.235584+00:00
-- url     : https://prove2.me/submissions/c8e4d70a-5c64-4e43-b806-60fbd9523061

import Theorems.hex_33.hex_ec.Thm_P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux2__d8379a124b6f
import Mathlib
import Definitions.hex_b3.hex_d3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ThetaInvolution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
private theorem UpperTheory.Reformulated.B.ThetaInvolution.Jgl_mul_self.{u_1} (R : Type u_1) [CommRing R] (m : ℕ) :
    UpperTheory.Reformulated.B.ThetaInvolution.Jgl R m * UpperTheory.Reformulated.B.ThetaInvolution.Jgl R m = 1 :=
  Units.ext (_root_.P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux2__d8379a124b6f m)

private theorem UpperTheory.Reformulated.B.ThetaInvolution.trInv_mul.{u_1} {n : Type} [Fintype n] [DecidableEq n] {R : Type u_1}
    [CommRing R] (g h : GL n R) :
    UpperTheory.Reformulated.B.ThetaInvolution.trInv (g * h) = UpperTheory.Reformulated.B.ThetaInvolution.trInv g * UpperTheory.Reformulated.B.ThetaInvolution.trInv h := by
  apply Units.ext
  change (((g * h)⁻¹ : GL n R) : Matrix n n R).transpose =
    ((g⁻¹ : GL n R) : Matrix n n R).transpose * ((h⁻¹ : GL n R) : Matrix n n R).transpose
  rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

private theorem UpperTheory.Reformulated.B.ThetaInvolution.trInv_trInv.{u_1} {n : Type} [Fintype n] [DecidableEq n] {R : Type u_1}
    [CommRing R] (g : GL n R) :
    UpperTheory.Reformulated.B.ThetaInvolution.trInv (UpperTheory.Reformulated.B.ThetaInvolution.trInv g) = g := by
  apply Units.ext
  change (g : Matrix n n R).transpose.transpose = (g : Matrix n n R)
  exact Matrix.transpose_transpose _

private theorem UpperTheory.Reformulated.B.ThetaInvolution.trInv_Jgl.{u_1} (R : Type u_1) [CommRing R] (m : ℕ) :
    UpperTheory.Reformulated.B.ThetaInvolution.trInv (UpperTheory.Reformulated.B.ThetaInvolution.Jgl R m) = UpperTheory.Reformulated.B.ThetaInvolution.Jgl R m := by
  apply Units.ext
  change (UpperTheory.Reformulated.B.ThetaInvolution.Jmat R m).transpose = UpperTheory.Reformulated.B.ThetaInvolution.Jmat R m
  ext i j
  simp only [Matrix.transpose_apply, UpperTheory.Reformulated.B.ThetaInvolution.Jmat]
  by_cases h : j = i.rev
  · rw [if_pos h, if_pos (by rw [h, Fin.rev_rev])]
  · rw [if_neg h, if_neg (fun e => h (by rw [e, Fin.rev_rev]))]

set_option autoImplicit false

namespace UpperTheory.Reformulated.B.ThetaInvolution.aux8
theorem _root_.solution.{u_1} :
    ∀ {m : ℕ} {R : Type u_1} [inst : CommRing R] (g : GL (Fin m) R), UpperTheory.Reformulated.B.ThetaInvolution.theta (UpperTheory.Reformulated.B.ThetaInvolution.theta g) = g := by
  intro m R _ g
  have hJ := UpperTheory.Reformulated.B.ThetaInvolution.Jgl_mul_self R m
  simp only [UpperTheory.Reformulated.B.ThetaInvolution.theta, UpperTheory.Reformulated.B.ThetaInvolution.trInv_mul, UpperTheory.Reformulated.B.ThetaInvolution.trInv_trInv,
    UpperTheory.Reformulated.B.ThetaInvolution.trInv_Jgl]
  calc _ = (UpperTheory.Reformulated.B.ThetaInvolution.Jgl R m * UpperTheory.Reformulated.B.ThetaInvolution.Jgl R m) * g *
        (UpperTheory.Reformulated.B.ThetaInvolution.Jgl R m * UpperTheory.Reformulated.B.ThetaInvolution.Jgl R m) := by simp only [mul_assoc]
    _ = g := by rw [hJ, one_mul, mul_one]
end UpperTheory.Reformulated.B.ThetaInvolution.aux8
