-- Prove2me | solution 1 for Auto.aux_kernelSequenceSeminorm_tensorSquareExtension_le_of_base_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:47:04.669413+00:00
-- url     : https://prove2.me/submissions/1cf26f86-ea0b-4008-8418-0647938aa5d8

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_37.hex_d5.Thm_Auto_aux_inductPositiveTerms_kernelSequenceSeminorm_tensorSquareExtension_le_of_base_majorant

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
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (M : ℤ → MKernel k) (G : ℕ → ℤ → MKernel k)
    (phi : ℤ → ℝ → ℝ) (A : ℝ≥0∞)
    (hM : ∀ j, MemW0 (M j))
    (hM_nonneg : ∀ j x, 0 ≤ M j x)
    (hG : ∀ N j, MemW0 (G N j))
    (hG_nonneg : ∀ N j x, 0 ≤ G N j x)
    (hG_sum : ∀ j x, Summable (fun N => G N j x))
    (hM_le : ∀ j x, M j x ≤ ∑' N, G N j x)
    (hphi : ∀ j, MemW0 (phi j))
    (hpartial : ∀ N, kernelSequenceSeminorm n (k + 1) (by omega) (by omega)
      (fun j => tensorSquareExtension (k + 1) (by omega) (Fin.last k)
        (fun x => ∑ r ∈ Finset.range N, G r j x) (phi j)) ≤ A) :
    kernelSequenceSeminorm n (k + 1) (by omega) (by omega)
      (fun j => tensorSquareExtension (k + 1) (by omega) (Fin.last k) (M j) (phi j)) ≤ A :=
  aux_inductPositiveTerms.kernelSequenceSeminorm_tensorSquareExtension_le_of_base_majorant
    hk hkn M G phi A hM hM_nonneg hG hG_nonneg hG_sum hM_le hphi hpartial
end Auto
