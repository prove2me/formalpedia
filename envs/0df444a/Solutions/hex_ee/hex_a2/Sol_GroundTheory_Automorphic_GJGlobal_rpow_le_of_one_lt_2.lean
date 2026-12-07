-- Prove2me | solution 2 for GroundTheory.Automorphic.GJGlobal.rpow_le_of_one_lt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:20:48.332863+00:00
-- url     : https://prove2.me/submissions/4ea444e9-edbc-42c8-a509-6581e6d66748

import Mathlib
import Definitions.hex_97.hex_f7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalTheta
import Definitions.hex_be.hex_d8.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField ComplexConjugate
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction AutomorphicForm RightCosetSpace GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution {s M : ℝ} (hs : 1 ≤ s) : s ^ M ≤ s ^ max M 0 := by 
  exact Real.rpow_le_rpow_of_exponent_le hs (le_max_left M 0)
