-- Prove2me | solution 3 for Formalism.HF.P.log_div_rpow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:59:50.884078+00:00
-- url     : https://prove2.me/submissions/a8e73ec9-d17c-4c53-a5f9-c33a8ca75957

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
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
