-- Prove2me | solution 1 for OAI.TraceConeClassification.ExtendedTrace.isClosed_finiteIdeal
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T14:32:28.539691+00:00
-- url     : https://prove2.me/submissions/2e692685-b702-48f5-be91-408872ce0ec0

import Definitions.hex_d0.hex_c8.Def_TraceIdealTransportFiniteIdeal

set_option autoImplicit false

open Filter Topology
open scoped NNReal ENNReal
open OAI OAI.TraceConeClassification OAI.TraceConeClassification.ExtendedTrace

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem solution (τ : ExtendedTrace A) : IsClosed (τ.finiteIdeal : Set A) :=
  NonUnitalStarSubalgebra.isClosed_topologicalClosure _
