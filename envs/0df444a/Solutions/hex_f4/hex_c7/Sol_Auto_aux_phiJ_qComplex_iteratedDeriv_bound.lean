-- Prove2me | solution 1 for Auto.aux_phiJ_qComplex_iteratedDeriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:26:14.358399+00:00
-- url     : https://prove2.me/submissions/bbf79c08-6d24-4817-b505-511b11732cfb

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_bc.hex_a2.Thm_Auto_aux_gaussianBumpEstimate_iteratedDeriv_ofReal


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (C : ℝ) (hbound : ∀ m : ℕ, m < 3 → ∀ x, |iteratedDeriv m q x| ≤ C)
    (m : ℕ) (hm : m < 3) (x : ℝ) :
    ‖iteratedDeriv m (aux_phiJ_qComplex q) x‖ ≤ C := by
  have hqm : ContDiff ℝ (m + 1) q :=
    hq.of_le (show (m + 1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) by
      exact WithTop.coe_le_coe.mpr le_top)
  rw [show aux_phiJ_qComplex q = fun y : ℝ => (q y : ℂ) by rfl,
    Auto.aux_gaussianBumpEstimate_iteratedDeriv_ofReal m q hqm x,
    Complex.norm_real, Real.norm_eq_abs]
  exact hbound m hm x
end Auto
