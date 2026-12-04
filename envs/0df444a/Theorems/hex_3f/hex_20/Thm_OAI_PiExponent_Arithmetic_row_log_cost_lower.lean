-- Prove2me | Theorems.hex_3f.hex_20.Thm_OAI_PiExponent_Arithmetic_row_log_cost_lower
-- name    : OAI.PiExponent.Arithmetic.row_log_cost_lower
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:14:19.072948+00:00
-- url     : https://prove2.me/theorems/3f20910f-126e-5410-8c16-6bee5c508ae3
-- title:
--   Cost of rounding the logarithmic weights
-- statement:
--   For a finite family of integer denominators with rounded logarithmic weights bounded below by $w_{\min}>0$, suppose the total rounded weight of a nonnegative integer exponent vector is at most $U$. Replacing rounded weights by exact logarithms decreases its weight by at most $U/w_{\min}$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Approximation/Arithmetic.lean#L296-L314

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.Arithmetic
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic

theorem OAI.PiExponent.Arithmetic.row_log_cost_lower {ι : Type*} (s : Finset ι)
    (a q : ι → ℕ) (wmin U : ℝ) (hmin : 0 < wmin)
    (hw : ∀ i ∈ s, wmin ≤ (⌈Real.log (q i)⌉₊ : ℝ))
    (hbudget : (∑ i ∈ s, (a i : ℝ) * (⌈Real.log (q i)⌉₊ : ℝ)) ≤ U) :
    (∑ i ∈ s, (a i : ℝ) * (⌈Real.log (q i)⌉₊ : ℝ)) - U / wmin ≤
      ∑ i ∈ s, (a i : ℝ) * Real.log (q i) := by sorry
