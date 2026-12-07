-- Prove2me | solution 3 for ChannelCapacity.Counterexample.permutationKernel_apply_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:00:09.240748+00:00
-- url     : https://prove2.me/submissions/77aa9c41-f913-414c-b497-01a974eb5b66

module
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Definitions.hex_59.hex_bc.Def_LeanPool_ChannelCapacity_NonDegeneracy
public import Definitions.hex_38.hex_0c.Def_LeanPool_ChannelCapacity_Counterexample
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open ProbabilityTheory
open scoped ENNReal NNReal
open ChannelCapacity ChannelCapacity.Counterexample
theorem solution (i : Fin 6) (y : Fin 3) :
    permutationKernel i {y} = rowPMF i y := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
