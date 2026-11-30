-- Prove2me | Theorems.hex_0f.hex_6b.Thm_Auto_caseOne_sum_range30_reindex
-- name    : Auto.caseOne_sum_range30_reindex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:00:26.397043+00:00
-- url     : https://prove2.me/theorems/0f6b9ad4-b3f9-4866-8f55-e341e51c6f48
-- title:
--   Auto: case One sum range30 reindex
-- statement:
--   Reindex the 30 natural-number witness slots as six multiset occurrences with five slots
--   each.  This preserves the occurrence multiplicities of the H-kernel package.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5473-L5511
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5473-L5511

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

theorem Auto.caseOne_sum_range30_reindex {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) {R : Type*} [AddCommMonoid R]
    (F : SequencePair × Fin 2 → R) :
    ∑ b ∈ caseOneB, F (caseOneSlotNat γ ι i b) =
      ∑ k : Fin 6, ∑ r : Fin 5,
        F (caseOneExactSlotOf (caseOneLambda γ ι i)
          (caseOneOccurrence (aux_hKernelGaussianMultiset γ i)
            (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm k)) r) := by sorry
