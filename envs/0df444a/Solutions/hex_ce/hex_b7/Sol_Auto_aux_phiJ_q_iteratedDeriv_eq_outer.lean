-- Prove2me | solution 1 for Auto.aux_phiJ_q_iteratedDeriv_eq_outer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:25:05.162521+00:00
-- url     : https://prove2.me/submissions/859111b7-11f0-4c24-a5de-f4a595fca872

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_c2.hex_32.Thm_Auto_aux_phiJ_q_eq_outer

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (A : Set ℝ) (theta p : ℝ → ℝ) (hAclosed : IsClosed A)
    (htheta_nonneg : ∀ x, 0 ≤ theta x)
    (hp_off : ∀ x ∉ A, p x = 0)
    {x : ℝ} (hx : x ∉ A) (m : ℕ) :
    iteratedDeriv m (aux_phiJ_q theta p) x = iteratedDeriv m (fun y => √2 * theta y) x := by
  exact (Set.EqOn.iteratedDeriv_of_isOpen
    (aux_phiJ_q_eq_outer theta p A htheta_nonneg hp_off)
    hAclosed.isOpen_compl m) hx
end Auto
