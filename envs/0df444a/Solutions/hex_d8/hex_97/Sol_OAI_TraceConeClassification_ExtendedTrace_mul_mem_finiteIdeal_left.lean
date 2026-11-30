-- Prove2me | solution 1 for OAI.TraceConeClassification.ExtendedTrace.mul_mem_finiteIdeal_left
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T14:33:04.401185+00:00
-- url     : https://prove2.me/submissions/d805856a-7629-48a1-ac87-d6923c5e0cb6

import Definitions.hex_d0.hex_c8.Def_TraceIdealTransportFiniteIdeal
import Theorems.hex_ee.hex_26.Thm_OAI_TraceConeClassification_ExtendedTrace_mul_mem_finiteSquareSet_left

set_option autoImplicit false

open Filter Topology
open scoped NNReal ENNReal
open OAI OAI.TraceConeClassification OAI.TraceConeClassification.ExtendedTrace

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem solution (τ : ExtendedTrace A) (x : A) {y : A} (hy : y ∈ τ.finiteIdeal) :
    x * y ∈ τ.finiteIdeal := by
  change y ∈ closure (τ.finiteSquareAlgebra : Set A) at hy
  change x * y ∈ closure (τ.finiteSquareAlgebra : Set A)
  exact (map_mem_closure (continuous_const.mul continuous_id) hy)
    (fun z hz => τ.mul_mem_finiteSquareSet_left x hz)
