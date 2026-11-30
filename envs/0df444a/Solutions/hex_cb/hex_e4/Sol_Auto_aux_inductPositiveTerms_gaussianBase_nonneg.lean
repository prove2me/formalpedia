-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.gaussianBase_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:30:35.690965+00:00
-- url     : https://prove2.me/submissions/7c199a70-2c71-4fc9-958a-e4766928755a

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_40.hex_ed.Thm_Auto_aux_dominatingGaussianTerm_nonneg
public import Theorems.hex_f9.hex_fd.Thm_Auto_aux_gammaGaussian_nonneg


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
    (b : ℕ) (hb : b ∈ w.B) (m : Fin 2 → ℕ) (j : ℤ)
    (x : RealVector γ.k × RealVector γ.k) :
    0 ≤ gaussianBase γ i ι w b m j x := by
  unfold gaussianBase
  apply mul_nonneg
  · apply mul_nonneg
    · apply Finset.prod_nonneg
      intro q _
      exact Auto.aux_gammaGaussian_nonneg γ q j _
    · exact aux_dominatingGaussianTerm_nonneg
        (w.scales b m) (w.scales_in_A b hb m) (w.orientation b) j _
  · apply Finset.prod_nonneg
    intro q _
    exact Auto.aux_gammaGaussian_nonneg γ q (j - 1) _
end Auto.aux_inductPositiveTerms
