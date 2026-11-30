-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.increaseDataKernel_eq_tensorSquareExtension
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:31:49.698981+00:00
-- url     : https://prove2.me/submissions/adc108a4-0987-44ac-8b65-926b430642e0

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
open Auto.aux_inductPositiveTerms
namespace Auto.aux_inductPositiveTerms
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (i : Fin γ.k) (ι : MultiplierIndex γ) (j : ℤ) :
    aux_increaseDataKernel γ hkn i ι j =
      tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
        (increaseBase γ hkn i ι j) (sigmaMultiplier γ ι i j) := by
  funext y
  have herase (x : RealVector (γ.k + 1)) :
      aux_eraseVector (γ.k + 1) (by omega) (Fin.last γ.k) x =
        fun q => x q.castSucc := by
    funext q
    simp [aux_eraseVector]
  simp only [aux_increaseDataKernel, tensorSquareExtension, increaseBase, herase]
end Auto.aux_inductPositiveTerms
