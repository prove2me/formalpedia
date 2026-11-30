-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.gaussianBase_tensorSquareExtension_eq_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:33:13.578963+00:00
-- url     : https://prove2.me/submissions/7f97afa5-75e5-40a8-af21-2cda50554d07

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_f9.hex_4b.Thm_Auto_aux_augmentedLast_sandwich_eq_explicit_tensorSquareExtension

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
    (b : ℕ) (hb : b ∈ w.B) (m : Fin 2 → ℕ) (j : ℤ) :
    tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
      (gaussianBase γ i ι w b m j) (sigmaMultiplier γ ι i j) =
    sandwichKernel (aux_augmentedIncreaseParameters γ i ι w b hb m)
      (aux_sMultiplierTensorSquare (aux_augmentedIncreaseParameters γ i ι w b hb m))
      (Fin.last γ.k) j := by
  symm
  funext y
  rw [show tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
      (gaussianBase γ i ι w b m j) (sigmaMultiplier γ ι i j) y =
      tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
        (fun x =>
          (∏ q ∈ Finset.univ.filter (fun q => q < i),
            gammaGaussian γ q j (x.1 q, x.2 q)) *
          aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j (x.1 i, x.2 i) *
          ∏ q ∈ Finset.univ.filter (fun q => i < q),
            gammaGaussian γ q (j - 1) (x.1 q, x.2 q))
        (sigmaMultiplier γ ι i j) y by
          unfold tensorSquareExtension gaussianBase
          rfl]
  exact congrFun
    (aux_augmentedLast_sandwich_eq_explicit_tensorSquareExtension γ i ι w b hb m j) y
end Auto.aux_inductPositiveTerms
