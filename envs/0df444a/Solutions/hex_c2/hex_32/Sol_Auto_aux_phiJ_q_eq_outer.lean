-- Prove2me | solution 1 for Auto.aux_phiJ_q_eq_outer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:30:30.006155+00:00
-- url     : https://prove2.me/submissions/9327f5f2-c3ab-4bcb-b088-8f61411174ed

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (theta p : ℝ → ℝ) (A : Set ℝ)
    (htheta_nonneg : ∀ x, 0 ≤ theta x)
    (hp_off : ∀ x ∉ A, p x = 0) :
    Set.EqOn (aux_phiJ_q theta p) (fun x => √2 * theta x) Aᶜ := by
  intro x hx
  unfold aux_phiJ_q
  rw [hp_off x hx]
  calc
    √(2 * theta x ^ 2 - 0) = √(2 * theta x ^ 2) := by ring_nf
    _ = √2 * √(theta x ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = √2 * theta x := by rw [Real.sqrt_sq (htheta_nonneg x)]
end Auto
