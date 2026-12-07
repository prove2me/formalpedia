-- Prove2me | solution 2 for ChannelCapacity.Counterexample.permutationKernel_apply_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:44:41.678614+00:00
-- url     : https://prove2.me/submissions/640b2333-0fce-425c-9af3-f59d0afa272d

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
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
