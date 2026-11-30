-- Prove2me | Theorems.hex_45.hex_d0.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoSlotNat_encode
-- name    : Auto.aux_caseTwo.ScratchCase2Witness.caseTwoSlotNat_encode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:03:20.116247+00:00
-- url     : https://prove2.me/theorems/45d06845-b236-512f-bef0-928433279e2f
-- title:
--   Scratch Case2 Witness: case Two Slot Nat encode
-- statement:
--   The Scratch Case2 Witness construction uses the case Two Slot Nat encode property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10389-L10396
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10389-L10396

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

theorem Auto.aux_caseTwo.ScratchCase2Witness.caseTwoSlotNat_encode {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lam : ℤ → ℝ) (k : Fin 6) (r : Fin 5) :
    caseTwoSlotNat γ i lam (k.1 * 5 + r.1) =
      caseTwoExactSlotOf lam
        (caseTwoOccurrence (aux_hKernelGaussianMultiset γ i)
          (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) r := by sorry
