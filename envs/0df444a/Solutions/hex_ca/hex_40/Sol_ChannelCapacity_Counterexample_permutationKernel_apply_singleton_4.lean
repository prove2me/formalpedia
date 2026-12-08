-- Prove2me | solution 4 for ChannelCapacity.Counterexample.permutationKernel_apply_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:02:28.652026+00:00
-- url     : https://prove2.me/submissions/aa7642ec-a215-4cd2-aeba-17af9700bb70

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold permutationKernel; try unfold rowPMF; first | rfl | simp_all | ring | omega | grind | aesop)
