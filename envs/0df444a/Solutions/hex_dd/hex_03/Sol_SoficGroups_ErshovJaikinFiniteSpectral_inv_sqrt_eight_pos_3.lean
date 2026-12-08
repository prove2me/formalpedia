-- Prove2me | solution 3 for SoficGroups.ErshovJaikinFiniteSpectral.inv_sqrt_eight_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:59:10.342728+00:00
-- url     : https://prove2.me/submissions/ecbfed43-50d6-4c81-b4ac-42773fbba78d

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.ErshovJaikinFiniteSpectral
open Filter Topology
universe u v
theorem solution : 0 < (Real.sqrt (8 : ℝ))⁻¹ := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
