-- Prove2me | Theorems.hex_20.hex_d7.Thm_LeCun1988_lagrangian_deriv_XN
-- name    : LeCun1988.lagrangian_deriv_XN
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:00:58.088828+00:00
-- url     : https://prove2.me/theorems/20d74b5e-a014-57c0-9419-c143821bbe2b
-- title:
--   Second condition, output layer
-- statement:
--   For $N\ge1$, if $C$ has derivative $g$ at $X(N)$, then $\partial L/\partial X(N)=g+B(N)$; its vanishing is the boundary condition $B(N)=-\nabla C$ (eq. 5).
-- source:
--   Y. LeCun, A Theoretical Framework for Back-Propagation, Proc. 1988 Connectionist Models Summer School (Morgan Kaufmann), pp. 21-28, http://yann.lecun.com/exdb/publis/pdf/lecun-88.pdf Section 2.2.2, eq. (5)

import Definitions.hex_56.hex_82.Def_LeCun1988_Defs
import Mathlib

namespace LeCun1988
theorem lagrangian_deriv_XN {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {C : E → ℝ} {F : ℕ → E → Θ → E} {N : ℕ} {X : ℕ → E}
    {W : ℕ → Θ} {B : ℕ → E →L[ℝ] ℝ} (hN : 1 ≤ N) {g : E →L[ℝ] ℝ} (hC : HasFDerivAt C g (X N)) :
    HasFDerivAt (fun x => lagrangian C F N (Function.update X N x) W B) (g + B N) (X N) := by sorry
end LeCun1988
