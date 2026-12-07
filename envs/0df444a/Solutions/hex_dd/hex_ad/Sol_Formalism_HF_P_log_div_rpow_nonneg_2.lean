-- Prove2me | solution 2 for Formalism.HF.P.log_div_rpow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:00:02.647485+00:00
-- url     : https://prove2.me/submissions/f815efb4-179c-4441-a107-4cf8f6e79e46

import Mathlib
import Definitions.hex_54.hex_0f.Def_Formalism_DirichletDensity_Statement
import Definitions.hex_25.hex_6e.Def_Formalism_DirichletDensity_DirichletDensityProofs_LogToDir
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set
noncomputable section
open Formalism Formalism.HF Formalism.HF.P
theorem solution (n : ℕ) (x : ℝ) : 0 ≤ Real.log n / (n : ℝ) ^ x := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
