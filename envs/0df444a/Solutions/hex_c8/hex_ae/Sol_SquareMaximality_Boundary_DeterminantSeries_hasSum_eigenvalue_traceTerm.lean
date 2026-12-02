-- Prove2me | solution 1 for SquareMaximality.Boundary.DeterminantSeries.hasSum_eigenvalue_traceTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:47:10.047988+00:00
-- url     : https://prove2.me/submissions/6a51e2b4-5084-43b8-b577-7d28518d1e7d

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.DeterminantSeries
open scoped BigOperators
namespace SquareMaximality.Boundary.DeterminantSeries
theorem _root_.solution {x : ℝ} (hx : |x| < 4) :
    HasSum (fun n : ℕ => x ^ (n + 1) /
      (((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (n + 1)))
      (-Real.log (1 - x / 4)) := by
  have hratio : |x / 4| < 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact (div_lt_one (by norm_num : (0 : ℝ) < 4)).2 hx
  have h := Real.hasSum_pow_div_log_of_abs_lt_one hratio
  refine HasSum.congr_fun h ?_
  intro n
  rw [div_pow]
  push_cast
  field_simp
end SquareMaximality.Boundary.DeterminantSeries
