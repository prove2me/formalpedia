-- Prove2me | Theorems.hex_14.hex_e9.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwo_sum_range30_reindex
-- name    : Auto.aux_caseTwo.ScratchCase2Witness.caseTwo_sum_range30_reindex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:04:45.210138+00:00
-- url     : https://prove2.me/theorems/14e96f2e-1e71-4ddd-910a-656ebc358bc5
-- title:
--   Scratch Case2 Witness: case Two sum range30 reindex
-- statement:
--   The Scratch Case2 Witness construction uses the case Two sum range30 reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10398-L10436
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10398-L10436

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

theorem Auto.aux_caseTwo.ScratchCase2Witness.caseTwo_sum_range30_reindex {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lam : ℤ → ℝ) {R : Type*} [AddCommMonoid R]
    (F : SequencePair × Fin 2 → R) :
    ∑ b ∈ caseTwoB, F (caseTwoSlotNat γ i lam b) =
      ∑ k : Fin 6, ∑ r : Fin 5,
        F (caseTwoExactSlotOf lam
          (caseTwoOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) r) := by sorry
