-- Prove2me | solution 1 for SquareMaximality.nat_le_of_log_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:56:48.636821+00:00
-- url     : https://prove2.me/submissions/395b91f6-52b7-4cd8-9a9f-67f377cccc29

import Mathlib
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hlog : Real.log (m : ℝ) ≤ Real.log (n : ℝ)) :
    m ≤ n := by
  have hmℝ : (0 : ℝ) < m := by exact_mod_cast hm
  have hnℝ : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp : Real.exp (Real.log (m : ℝ)) ≤ Real.exp (Real.log (n : ℝ)) :=
    Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hmℝ, Real.exp_log hnℝ] at hexp
  exact_mod_cast hexp
end SquareMaximality
