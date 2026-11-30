-- Prove2me | solution 1 for Auto.aux_augmentedLast_sandwich_eq_explicit_tensorSquareExtension
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:32:15.655575+00:00
-- url     : https://prove2.me/submissions/5bb86152-2a8f-44a0-a11a-06b4a3f0cd41

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_b0.hex_55.Thm_Auto_aux_augmentedLastBaseKernel_eq_explicit
public import Theorems.hex_0f.hex_1c.Thm_Auto_aux_augmentedLast_sandwich_eq_tensorSquareExtension

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (b : ℕ) (hb : b ∈ w.B) (m : Fin 2 → ℕ) (j : ℤ) :
    sandwichKernel (aux_augmentedIncreaseParameters γ i ι w b hb m)
      (aux_sMultiplierTensorSquare (aux_augmentedIncreaseParameters γ i ι w b hb m))
      (Fin.last γ.k) j =
    tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
      (fun x =>
        (∏ q ∈ Finset.univ.filter (fun q => q < i),
          gammaGaussian γ q j (x.1 q, x.2 q)) *
        aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j (x.1 i, x.2 i) *
        ∏ q ∈ Finset.univ.filter (fun q => i < q),
          gammaGaussian γ q (j - 1) (x.1 q, x.2 q))
      (sigmaMultiplier γ ι i j) := by
  rw [aux_augmentedLast_sandwich_eq_tensorSquareExtension,
    aux_augmentedLastBaseKernel_eq_explicit]
  rfl
end Auto
