-- Prove2me | solution 1 for Auto.aux_phiJ_P_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:27:17.860404+00:00
-- url     : https://prove2.me/submissions/97d2138e-5a39-4002-b310-09d949c03628

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_bd.hex_07.Thm_Auto_fourierDiagonalRealEven


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (Psi : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ)
    (hsym : ∀ u : EuclideanSpace ℝ (Fin 2),
      Psi u = Psi (Auto.aux_swapTwo u)) (xi : ℝ) :
    aux_phiJ_P Psi (-xi) = aux_phiJ_P Psi xi := by
  obtain ⟨_, heven⟩ :=
    Auto.fourierDiagonalRealEven
      (Psi : EuclideanSpace ℝ (Fin 2) → ℝ) hsym
  simpa only [aux_phiJ_P, neg_neg] using heven xi
end Auto
