-- Prove2me | solution 1 for Auto.aux_diagonalBand_eq_smoothing_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:06:21.530587+00:00
-- url     : https://prove2.me/submissions/6d888164-3aed-442a-8795-68cddb934ae9

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_27.hex_58.Thm_Auto_aux_diagonalSmoothing_integrand_integrable
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (M : ℤ → RealPlane → ℝ) (hM : ∀ j, MemW0 (M j)) (a : ℤ → ℝ)
    (ha : SpacedSequence a)
    (h : ℕ) (j : ℤ) :
    aux_diagonalBandKernel M a h j =
      aux_largeScaleSmoothing (M j) (rhoLowerScale a h j) -
        aux_largeScaleSmoothing (M j) (rhoUpperScale a h j) := by
  have hlow : 0 < rhoLowerScale a h j := by
    have hprev : 0 < a (j - 1) := aux_spacedSequence_pos ha _
    have hj : 0 < a j := aux_spacedSequence_pos ha _
    cases h with
    | zero => simpa [rhoLowerScale] using hprev
    | succ h =>
        rw [rhoLowerScale, if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one]
        exact mul_pos (pow_pos (by norm_num) _) hj
  have hupper : 0 < rhoUpperScale a h j := by
    have hj : 0 < a j := aux_spacedSequence_pos ha _
    exact mul_pos (pow_pos (by norm_num) _) hj
  funext v
  rw [Pi.sub_apply]
  change (∫ q : ℝ, M j (v.1 - q, v.2 - q) *
      (standardBumpRescale (rhoLowerScale a h j) q -
        standardBumpRescale (rhoUpperScale a h j) q)) =
    (∫ q : ℝ, M j (v.1 - q, v.2 - q) * standardBumpRescale (rhoLowerScale a h j) q) -
      ∫ q : ℝ, M j (v.1 - q, v.2 - q) * standardBumpRescale (rhoUpperScale a h j) q
  rw [← integral_sub
    (aux_diagonalSmoothing_integrand_integrable (M j) (hM j) v hlow)
    (aux_diagonalSmoothing_integrand_integrable (M j) (hM j) v hupper)]
  apply integral_congr_ae
  filter_upwards [] with p
  ring
end Auto
