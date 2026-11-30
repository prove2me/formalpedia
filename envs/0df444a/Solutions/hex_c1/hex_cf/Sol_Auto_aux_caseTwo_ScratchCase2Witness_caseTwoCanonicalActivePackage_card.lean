-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Witness.caseTwoCanonicalActivePackage_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:43:22.078168+00:00
-- url     : https://prove2.me/submissions/0b8f7129-e4d8-4ceb-88d2-1419db9f16fc

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Witness
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lam : ℤ → ℝ) :
    (caseTwoActivePackage lam (aux_hKernelGaussianMultiset γ i)).card =
      if γ.orientation i = 0 then 18 else 14 := by
  classical
  by_cases h : γ.orientation i = 0 <;>
    simp [caseTwoActivePackage, caseTwoActiveSlots, aux_hKernelGaussianMultiset, h]
end Auto.aux_caseTwo.ScratchCase2Witness
