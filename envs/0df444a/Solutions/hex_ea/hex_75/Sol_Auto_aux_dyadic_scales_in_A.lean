-- Prove2me | solution 1 for Auto.aux_dyadic_scales_in_A
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:42:16.245887+00:00
-- url     : https://prove2.me/submissions/d2d55d84-82a1-4f71-af28-b8d3f08a843f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    (B : Finset ℕ) (p : ℕ → SequencePair)
    (hp : ∀ b ∈ B, ∀ r : Fin 2, SpacedSequence (p b r)) :
    ∀ b ∈ B, ∀ m : Fin 2 → ℕ, ∀ r : Fin 2,
      SpacedSequence (fun k => (2 : ℝ) ^ (m r) * p b r k) := by
  intro b hb m r
  exact smul_mem_A (hp b hb r) (pow_pos (by norm_num) _)
end Auto
