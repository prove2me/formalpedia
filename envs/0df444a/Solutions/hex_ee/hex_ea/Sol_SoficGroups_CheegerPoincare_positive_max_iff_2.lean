-- Prove2me | solution 2 for SoficGroups.CheegerPoincare.positive_max_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:00:26.166038+00:00
-- url     : https://prove2.me/submissions/a84210e0-9afb-4f11-ab96-ef09300c209f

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
  first | exact Iff.rfl | rfl | simp
