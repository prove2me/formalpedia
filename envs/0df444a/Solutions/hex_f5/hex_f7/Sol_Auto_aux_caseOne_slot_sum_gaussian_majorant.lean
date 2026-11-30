-- Prove2me | solution 1 for Auto.aux_caseOne_slot_sum_gaussian_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:52.882219+00:00
-- url     : https://prove2.me/submissions/dd7a23a9-156f-486a-a70d-57b855d05fbd

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_52.hex_9d.Thm_Auto_caseOneSlotNat_spaced
public import Theorems.hex_5f.hex_98.Thm_Auto_aux_dyadic_gaussian_pair_summable
public import Theorems.hex_1c.hex_a4.Thm_Auto_aux_caseOne_slot_gaussian_majorant

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k)
    (j : ℤ) (v : RealPlane) :
    ∑ b ∈ caseOneB,
      aux_caseOneSlotProduct j v (caseOneSlotNat γ ι i b) ≤
      8 * Real.exp (2 * Real.pi) *
        ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
          ∑ b ∈ caseOneB,
            aux_dominatingGaussianTerm (caseOneScales γ ι i b m)
              (caseOneOrientation γ ι i b) j v := by
  classical
  let T : ℕ → (Fin 2 → ℕ) → ℝ := fun b m =>
    aux_gaussianDominationWeight m *
      aux_dominatingGaussianTerm (caseOneScales γ ι i b m)
        (caseOneOrientation γ ι i b) j v
  have hslot (b : ℕ) (hb : b ∈ caseOneB) :
      aux_caseOneSlotProduct j v (caseOneSlotNat γ ι i b) ≤
        (8 * Real.exp (2 * Real.pi)) * ∑' m : Fin 2 → ℕ, T b m := by
    have hbase := aux_caseOne_slot_gaussian_majorant
      (caseOneSlotNat γ ι i b).1 (caseOneSlotNat_spaced γ ι i b)
      (caseOneSlotNat γ ι i b).2 j v
    change aux_caseOneSlotProduct j v (caseOneSlotNat γ ι i b) ≤
      (8 * Real.exp (2 * Real.pi)) * ∑' m : Fin 2 → ℕ,
        aux_gaussianDominationWeight m *
          aux_dominatingGaussianTerm (caseOneScales γ ι i b m)
            (caseOneOrientation γ ι i b) j v
    unfold caseOneScales caseOneOrientation
    exact hbase
  have hsum (b : ℕ) (hb : b ∈ caseOneB) : Summable (T b) := by
    have hbase := aux_dyadic_gaussian_pair_summable
      (caseOneSlotNat γ ι i b).1 (caseOneSlotNat_spaced γ ι i b)
      (caseOneSlotNat γ ι i b).2 j v
    change Summable (fun m : Fin 2 → ℕ =>
      aux_gaussianDominationWeight m *
        aux_dominatingGaussianTerm (caseOneScales γ ι i b m)
          (caseOneOrientation γ ι i b) j v)
    unfold caseOneScales caseOneOrientation
    exact hbase
  calc
    ∑ b ∈ caseOneB,
        aux_caseOneSlotProduct j v (caseOneSlotNat γ ι i b) ≤
        ∑ b ∈ caseOneB, (8 * Real.exp (2 * Real.pi)) * ∑' m : Fin 2 → ℕ, T b m :=
      Finset.sum_le_sum fun b hb => hslot b hb
    _ = (8 * Real.exp (2 * Real.pi)) * ∑ b ∈ caseOneB, ∑' m : Fin 2 → ℕ, T b m := by
      rw [Finset.mul_sum]
    _ = (8 * Real.exp (2 * Real.pi)) * ∑' m : Fin 2 → ℕ, ∑ b ∈ caseOneB, T b m := by
      rw [Summable.tsum_finsetSum hsum]
    _ = _ := by
      congr 2
      funext m
      dsimp [T]
      rw [Finset.mul_sum]
end Auto
