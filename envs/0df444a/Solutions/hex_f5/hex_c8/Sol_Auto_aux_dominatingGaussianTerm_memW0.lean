-- Prove2me | solution 1 for Auto.aux_dominatingGaussianTerm_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:27:36.988512+00:00
-- url     : https://prove2.me/submissions/2b72f420-04f1-4bd1-93e8-74d36f8f1556

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos
public import Theorems.hex_35.hex_1e.Thm_Auto_aux_twoDimensionalGaussian_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (p : SequencePair)
    (hp : ∀ r : Fin 2, SpacedSequence (p r)) (u : Fin 2) (j : ℤ) :
    MemW0 (aux_dominatingGaussianTerm p u j) := by
  unfold aux_dominatingGaussianTerm
  apply aux_twoDimensionalGaussian_memW0
  intro r
  exact aux_spacedSequence_pos (hp r) j
end Auto
