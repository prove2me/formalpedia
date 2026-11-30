-- Prove2me | solution 1 for Auto.aux_sMultiplierTensorSquare_memDoubleSequence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:21:56.706423+00:00
-- url     : https://prove2.me/submissions/d522c4af-5c50-4740-b0f1-109e815bdf84

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_fc.hex_9e.Thm_Auto_MemW0_aux_mul_prod
public import Theorems.hex_c8.hex_b5.Thm_Auto_sMultiplier_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) :
    MemDoubleSequence γ.k (aux_sMultiplierTensorSquare γ) := by
  intro i j
  exact (sMultiplier_memW0 γ i j).aux_mul_prod (sMultiplier_memW0 γ i j)
end Auto
