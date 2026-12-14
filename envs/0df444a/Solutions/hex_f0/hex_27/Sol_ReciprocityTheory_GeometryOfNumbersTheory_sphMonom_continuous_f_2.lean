-- Prove2me | solution 2 for ReciprocityTheory.GeometryOfNumbersTheory.sphMonom_continuous_f
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:29:21.262745+00:00
-- url     : https://prove2.me/submissions/d67eaccf-4269-4115-86f3-ddb2c535e055

import Mathlib
import Definitions.hex_bd.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_GaussSt
import Definitions.hex_79.hex_f0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_MonomStA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open MeasureTheory Metric Set
variable {N : ℕ}
theorem solution (a b : Fin N → ℕ) :
    Continuous fun z : Fin N → ℂ => starRingEnd ℂ (monoC a z) * monoC b z := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold starRingEnd; try unfold monoC; first | fun_prop | continuity | measurability | simp_all | aesop)
