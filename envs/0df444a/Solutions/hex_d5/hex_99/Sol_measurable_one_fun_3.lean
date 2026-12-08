-- Prove2me | solution 3 for measurable_one_fun
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:08.40366+00:00
-- url     : https://prove2.me/submissions/003d91cf-d816-46ed-95cd-8bec5ea7095c

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem solution : Measurable (fun _ : ℂ => (1 : ℝ)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
