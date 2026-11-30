-- Prove2me | solution 1 for SYK.CLT.Setting.logLinearError_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:14:06.272275+00:00
-- url     : https://prove2.me/submissions/00269d27-e5d4-4fa2-9ddf-48ba5e32667b

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_5e.hex_01.Def_SYK_CLT_Log_Taylor
public import Theorems.hex_9b.hex_d5.Thm_SYK_CLT_Setting_Y_pos

section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace SYK.CLT
private theorem log_linear_error_nonneg {y : ℝ} (hy : 0 < y) :
    0 ≤ y - 1 - Real.log y := by
  linarith [Real.log_le_sub_one_of_pos hy]
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (g : CouplingSpace (S.N n) q) :
    0 ≤ S.logLinearError β n g :=
  log_linear_error_nonneg (S.Y_pos β n g)
end Setting
end SYK.CLT
