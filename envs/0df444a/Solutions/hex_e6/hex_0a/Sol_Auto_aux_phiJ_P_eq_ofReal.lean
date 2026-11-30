-- Prove2me | solution 1 for Auto.aux_phiJ_P_eq_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:45:30.407748+00:00
-- url     : https://prove2.me/submissions/0abcce1d-7058-4be4-80a8-70353bd799a3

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
      Psi u = Psi (Auto.aux_swapTwo u)) :
    aux_phiJ_P Psi = fun xi => (aux_phiJ_p Psi xi : ℂ) := by
  funext xi
  obtain ⟨hreal, _⟩ :=
    Auto.fourierDiagonalRealEven
      (Psi : EuclideanSpace ℝ (Fin 2) → ℝ) hsym
  rcases hreal xi with ⟨r, hr⟩
  change FourierTransform.fourier (fun u => (Psi u : ℂ))
      (WithLp.toLp 2 ![xi, -xi]) =
    ((FourierTransform.fourier (fun u => (Psi u : ℂ))
      (WithLp.toLp 2 ![xi, -xi])).re : ℂ)
  rw [hr]
  norm_num
end Auto
