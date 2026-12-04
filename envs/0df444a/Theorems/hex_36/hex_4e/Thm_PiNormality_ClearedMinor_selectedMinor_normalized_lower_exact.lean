-- Prove2me | Theorems.hex_36.hex_4e.Thm_PiNormality_ClearedMinor_selectedMinor_normalized_lower_exact
-- name    : PiNormality.ClearedMinor.selectedMinor_normalized_lower_exact
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:11.434939+00:00
-- url     : https://prove2.me/theorems/364e8bc3-69ea-5578-941a-3e021fa81937
-- title:
--   Normalized arithmetic lower estimate for a selected minor
-- statement:
--   Let $M$ be the row count and $H$ the height. Under the label-count and cost hypotheses, the logarithm of the absolute value of the selected determinant divided by $MH$ is at least $-1+(1-\eta)A-(4\log(2)Fm/v_0+1/w_{\min})$. The last two terms account for the Taylor denominators and logarithmic rounding.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchClearedMinor.lean#L282-L332

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.ClearedRows
open PiNormality.ClearedMinor

theorem PiNormality.ClearedMinor.selectedMinor_normalized_lower_exact {m K : ℕ} {w0 v0 θ F H wmin A η : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : 2 ≤ b) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (hK : 0 < K) (hv0 : 0 < v0) (hθ : 0 < θ) (hH : 0 < H)
    (hF : 0 ≤ F) (hA : 0 ≤ A) (hmin : 0 < wmin) (hwm : ∀ i, wmin ≤ logWeights q i)
    (hcount : ((K * (⌊H / w0⌋₊ + 1) * (realWeightedSimplex (logWeights q) (A * H)).card : ℕ) : ℝ) ≤
      η * (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ))
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
      -1 + (1 - η) * A - (TaylorDenominator.logConstant * F * m / v0 + 1 / wmin) ≤
      Real.log ‖(selectedMinor K w0 v0 θ F H p q selection).det‖ /
        ((Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) * H) := by sorry
