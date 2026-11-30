-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.increaseBase_le_tsum_gaussianPartialTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:34:45.192477+00:00
-- url     : https://prove2.me/submissions/4ed52cea-3fbb-4e5a-a618-e7e405541a2b

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_9e.hex_42.Thm_Auto_aux_inductPositiveTerms_increaseBase_eq_outer_mul_abs
public import Theorems.hex_ec.hex_69.Thm_Auto_aux_inductPositiveTerms_outerGaussianProduct_nonneg
public import Theorems.hex_16.hex_5a.Thm_Auto_aux_inductPositiveTerms_gaussianPartialTerm_eq_outer

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms
namespace Auto.aux_inductPositiveTerms
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (j : ℤ) (x : RealVector γ.k × RealVector γ.k) :
    increaseBase γ hkn i ι j x ≤
      ∑' N : ℕ, gaussianPartialTerm γ i ι w C N j x := by
  let S : (Fin 2 → ℕ) → ℝ := fun m =>
    aux_gaussianDominationWeight m *
      ∑ b ∈ w.B,
        aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j
          (x.1 i, x.2 i)
  let H : (Fin 2 → ℕ) → ℝ := fun m =>
    C * Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
      outerGaussianProduct γ i j x * S m
  have hS : Summable S := w.series_summable j (x.1 i, x.2 i)
  have hmul := mul_le_mul_of_nonneg_left (w.estimate j (x.1 i, x.2 i))
    (outerGaussianProduct_nonneg γ i j x)
  rw [increaseBase_eq_outer_mul_abs]
  calc
    outerGaussianProduct γ i j x *
        |nMultiplier γ hkn ι i j (x.1 i, x.2 i)| ≤
        outerGaussianProduct γ i j x *
          (C * Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) * ∑' m, S m) := by
            have hpow : Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) =
                Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) := by
              congr 1
              ring
            rw [hpow]
            simpa [S] using hmul
    _ = ∑' m, H m := by
      rw [show (fun m => H m) = fun m =>
          (C * Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
            outerGaussianProduct γ i j x) * S m by
          funext m
          dsimp [H]]
      rw [tsum_mul_left]
      dsimp [H]
      ring
    _ = ∑' N : ℕ, gaussianPartialTerm γ i ι w C N j x := by
      rw [← finTwoNatEnum.tsum_eq H]
      apply tsum_congr
      intro N
      exact (gaussianPartialTerm_eq_outer γ i ι w C N j x).symm
end Auto.aux_inductPositiveTerms
