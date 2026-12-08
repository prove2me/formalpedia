-- Prove2me | solution 3 for SoficGroups.CheegerPoincare.positive_max_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:59:11.934044+00:00
-- url     : https://prove2.me/submissions/b8366bed-0d9f-4aec-b400-6e39869eac0d

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open Filter Topology
universe u v w
open scoped Pointwise commutatorElement symmDiff
open SoficGroups.CheegerPoincare
open scoped BigOperators
theorem solution (a : ℝ) : 0 < max a 0 ↔ 0 < a := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold max; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
