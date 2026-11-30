-- Prove2me | solution 1 for Auto.aux_caseOneExactM1Scale_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:54.349145+00:00
-- url     : https://prove2.me/submissions/665b662d-0ba6-45fd-81fe-514a343b3d24

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_64.hex_58.Thm_Auto_max_mem_A
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (q : SequencePair × Fin 2)
    (hq : ∀ r : Fin 2, SpacedSequence (q.1 r)) :
    SpacedSequence (aux_caseOneExactM1Scale q) := by
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  by_cases hu : q.2 = 0
  · simp only [aux_caseOneExactM1Scale, hu, Fin.isValue, ↓reduceIte]
    exact smul_mem_A (max_mem_A (hq 0) (hq 1)) (inv_pos.mpr hsqrt)
  · simpa [aux_caseOneExactM1Scale, hu] using hq 1
end Auto
