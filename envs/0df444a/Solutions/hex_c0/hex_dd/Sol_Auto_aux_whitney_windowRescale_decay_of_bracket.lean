-- Prove2me | solution 1 for Auto.aux_whitney_windowRescale_decay_of_bracket
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:17:08.891213+00:00
-- url     : https://prove2.me/submissions/8060ce5f-e362-4fd0-9954-e21dbd545148

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (phi : SchwartzMap ℝ ℝ) (C : ℝ)
    (hphi : ∀ x : ℝ, |phi x| ≤ C * bracketBump x ^ 2)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |aux_windowRescale phi t x| ≤ C * scaledBracketBump 2 t x := by
  have h := hphi (t⁻¹ * x)
  unfold aux_windowRescale
  rw [abs_mul, abs_of_pos (inv_pos.mpr ht)]
  calc
    t⁻¹ * |phi (t⁻¹ * x)| ≤
        t⁻¹ * (C * bracketBump (t⁻¹ * x) ^ 2) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)
    _ = C * scaledBracketBump 2 t x := by
      unfold scaledBracketBump bracketBump
      ring
end Auto
