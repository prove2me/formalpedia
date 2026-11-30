-- Prove2me | solution 1 for Auto.aux_lMultiplier_truncation_decomp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:47:15.596243+00:00
-- url     : https://prove2.me/submissions/d6a1c8d6-285b-4d30-a2f1-c8315ca6cf17

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_c8.hex_06.Thm_Auto_aux_int_natAbs_le_iff

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n) (N : ℕ)
    (hN : geometricDelta γ < N) :
    aux_multiplierIndexTruncation γ N =
      (aux_lMultiplierNegIndices N ∪ aux_lMultiplierVerticalIndices (geometricDelta γ)) ∪
        aux_lMultiplierPosIndices N := by
  classical
  ext x
  rcases x with ⟨h, l⟩
  simp [aux_multiplierIndexTruncation, multiplierIndexSet, aux_lMultiplierNegIndices,
    aux_lMultiplierVerticalIndices, aux_lMultiplierPosIndices, aux_int_natAbs_le_iff]
  omega
end Auto
