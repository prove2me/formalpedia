-- Prove2me | solution 1 for Auto.aux_phiJ_p_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:26:55.080551+00:00
-- url     : https://prove2.me/submissions/2152898b-076a-4487-bdd8-b394b53396c7

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_fe.hex_c8.Thm_Auto_phiPosV2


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
      Psi u = Psi (Auto.aux_swapTwo u))
    (hpos : ∀ g : ℝ → ℝ, Auto.aux_bounded g →
      0 ≤ ∫ u : EuclideanSpace ℝ (Fin 2), g (u 0) * g (u 1) * Psi u)
    (xi : ℝ) : 0 ≤ aux_phiJ_p Psi xi := by
  exact Auto.phiPosV2
    (Psi : EuclideanSpace ℝ (Fin 2) → ℝ) hsym hpos xi
end Auto
