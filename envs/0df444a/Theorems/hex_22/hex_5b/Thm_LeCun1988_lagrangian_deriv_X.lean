-- Prove2me | Theorems.hex_22.hex_5b.Thm_LeCun1988_lagrangian_deriv_X
-- name    : LeCun1988.lagrangian_deriv_X
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:00:46.100554+00:00
-- url     : https://prove2.me/theorems/225b0e36-9fea-5173-9ae0-dfe9a6e568bc
-- title:
--   Second condition, hidden layers
-- statement:
--   For $1\le j<N$, if $F_j$ has $x$-derivative $DX_j$ at $X(j)$, then $\partial L/\partial X(j)=B(j)-B(j+1)\circ DX_j$; its vanishing is the backward recursion.
-- source:
--   Y. LeCun, A Theoretical Framework for Back-Propagation, Proc. 1988 Connectionist Models Summer School (Morgan Kaufmann), pp. 21-28, http://yann.lecun.com/exdb/publis/pdf/lecun-88.pdf Section 2.2.2

import Definitions.hex_56.hex_82.Def_LeCun1988_Defs
import Mathlib

namespace LeCun1988
theorem lagrangian_deriv_X {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {C : E → ℝ} {F : ℕ → E → Θ → E} {N : ℕ} {X : ℕ → E}
    {W : ℕ → Θ} {B : ℕ → E →L[ℝ] ℝ} {j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N) {DXj : E →L[ℝ] E}
    (hDX : HasFDerivAt (fun x => F j x (W j)) DXj (X j)) :
    HasFDerivAt (fun x => lagrangian C F N (Function.update X j x) W B)
      (B j - (B (j + 1)).comp DXj) (X j) := by sorry
end LeCun1988
