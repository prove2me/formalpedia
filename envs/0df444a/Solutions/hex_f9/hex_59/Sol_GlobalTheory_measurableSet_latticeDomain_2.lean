-- Prove2me | solution 2 for GlobalTheory.measurableSet_latticeDomain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:25:05.906493+00:00
-- url     : https://prove2.me/submissions/ce067a1a-adf8-4ab7-b34b-13134ff1ed84

import Mathlib
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module Submodule Set
open GlobalTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [MeasurableSpace E] [BorelSpace E]
theorem solution : MeasurableSet (latticeDomain L) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold latticeDomain; first | fun_prop | continuity | measurability | simp_all | aesop)
