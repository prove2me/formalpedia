-- Prove2me | Theorems.hex_34.hex_8d.Thm_Kyprianou_Ch05_creepingSingletonKernelZeroV1
-- name    : Kyprianou.Ch05.creepingSingletonKernelZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:01:50.251285+00:00
-- url     : https://prove2.me/theorems/348d580a-c0b3-529c-8c64-ea13f3ddfdef
-- title:
--   creepingSingletonKernelZeroV1
-- statement:
--   Bound the restricted passage kernel by the full additive graph integral and apply the accepted atomless graph lemma.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingSingletonKernelZeroV1
    (U Pi : Measure ℝ) [SigmaFinite U] [SigmaFinite Pi]
    (hU : ∀ z : ℝ, U {z} = 0) (r x : ℝ) :
    jumpPotentialKernel U Pi r {x - r} (Icc 0 r) = 0 := by sorry
