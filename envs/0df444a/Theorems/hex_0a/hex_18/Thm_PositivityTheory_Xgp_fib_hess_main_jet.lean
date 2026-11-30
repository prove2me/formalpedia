-- Prove2me | Theorems.hex_0a.hex_18.Thm_PositivityTheory_Xgp_fib_hess_main_jet
-- name    : PositivityTheory.Xgp.fib_hess.main_jet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:53:32.512319+00:00
-- url     : https://prove2.me/theorems/0a184699-82a9-5878-b4ac-00e907c0748b
-- title:
--   fib hess: main jet
-- statement:
--   The fib hess construction uses the main jet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/SecondDerivativeOfEventuallyEq.lean#L128-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/SecondDerivativeOfEventuallyEq.lean#L128-L160

import Mathlib
import Definitions.hex_bf.hex_c6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_SecondDerivativeOfEventuallyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.fib_hess
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem PositivityTheory.Xgp.fib_hess.main_jet {z : E} {x w A00 A01 A10 A11 B00 upperOffDiagonalCoeff lowerOffDiagonalCoeff ToralGalois : E → ℝ} {x0 w0 : ℝ}
    {Lx Lw : E → ℝ} {a00 a01 a10 a11 b00 b01 b10 b11 : E → E → ℝ}
    (hx : J x z x0 Lx (fun _ _ => 0)) (hw : J w z w0 Lw (fun _ _ => 0))
    (h00 : J A00 z 1 (fun _ => 0) a00) (h01 : J A01 z 0 (fun _ => 0) a01)
    (h10 : J A10 z 0 (fun _ => 0) a10) (h11 : J A11 z 1 (fun _ => 0) a11)
    (k00 : J B00 z 0 (fun _ => 0) b00) (k01 : J upperOffDiagonalCoeff z 0 (fun _ => 0) b01)
    (k10 : J lowerOffDiagonalCoeff z 0 (fun _ => 0) b10) (k11 : J ToralGalois z 0 (fun _ => 0) b11)
    {φ : E → ℝ}
    (hφ : ∀ y, φ y = -Real.log (A00 y + x y * (A01 y + A10 y) + w y * (lowerOffDiagonalCoeff y + -upperOffDiagonalCoeff y)
        + (x y * x y + w y * w y) * A11 y)
      + (1 / 2) * Real.log (A00 y * A11 y + -(B00 y * ToralGalois y) + -(A01 y * A10 y) + upperOffDiagonalCoeff y * lowerOffDiagonalCoeff y)) :
    ContDiffAt ℝ 2 φ z ∧ ∀ u v, fderiv ℝ (fderiv ℝ φ) z u v =
      -((1 + (x0 ^ 2 + w0 ^ 2))⁻¹ * (a00 u v + x0 * (a01 u v + a10 u v) + w0 * (b10 u v - b01 u v)
          + (x0 ^ 2 + w0 ^ 2) * a11 u v + 2 * (Lx u * Lx v + Lw u * Lw v))
        - (2 * x0 * Lx u + 2 * w0 * Lw u) * (2 * x0 * Lx v + 2 * w0 * Lw v)
          / (1 + (x0 ^ 2 + w0 ^ 2)) ^ 2) + (1 / 2) * (a00 u v + a11 u v) := by sorry
