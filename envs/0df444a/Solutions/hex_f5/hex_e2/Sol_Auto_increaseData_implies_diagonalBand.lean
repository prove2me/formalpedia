-- Prove2me | solution 1 for Auto.increaseData_implies_diagonalBand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:35:44.068838+00:00
-- url     : https://prove2.me/submissions/fbbdaca4-18d5-403e-b273-af63dbe0ef0a

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution {n k : ℕ} {C : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n - 1) (hC : 1 ≤ C) :
    IncreaseData n k C hk hkn hC →
      DiagonalBand n k (C_increaseDataImpliesDiagonalBand k n C) hk hkn
        (aux_one_le_C_increaseDataImpliesDiagonalBand k n hC) :=
  aux_increaseDataDiagonal.impl hk hkn hC
end Auto
