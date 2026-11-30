-- Prove2me | solution 1 for Auto.gaussDominationCase3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:16:03.253541+00:00
-- url     : https://prove2.me/submissions/dbc0173a-5f90-4088-9173-a1a8e7d6febd

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_d1.hex_1d.Thm_Auto_aux_caseThree_scratch_gaussDominationCase3

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (i : Fin γ.k) (ι : MultiplierIndex γ)
    (hzero : ι.1.1 = 0) (hvertical : ι.1.2.natAbs ≤ geometricDelta γ) :
    aux_GaussianDominationConclusion γ hkn i ι C_gaussDominationCase3 := by
  exact aux_caseThree.scratch_gaussDominationCase3
    γ hkn i ι hzero hvertical
end Auto
