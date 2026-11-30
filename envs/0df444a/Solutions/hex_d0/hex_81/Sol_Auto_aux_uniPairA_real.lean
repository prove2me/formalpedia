-- Prove2me | solution 1 for Auto.aux_uniPairA_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:56:43.931554+00:00
-- url     : https://prove2.me/submissions/e6f823d6-73b8-4ac4-83c5-1619eaa1f66f

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_2a.hex_5d.Thm_Auto_aux_uniPairPhase_mem

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧ aux_uniPairA x = r := by
  refine ⟨aux_uniPairAReal x, ?_, rfl⟩
  have hp := aux_uniPairPhase_mem x
  constructor
  · apply Real.cos_nonneg_of_mem_Icc
    constructor
    · linarith [hp.1, Real.pi_pos]
    · exact hp.2
  · exact Real.cos_le_one _
end Auto
