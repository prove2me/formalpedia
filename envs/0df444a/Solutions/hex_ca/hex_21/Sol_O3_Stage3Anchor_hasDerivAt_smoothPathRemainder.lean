-- Prove2me | solution 1 for O3.Stage3Anchor.hasDerivAt_smoothPathRemainder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:39:16.47101+00:00
-- url     : https://prove2.me/submissions/65f6acd7-d8b0-4ce3-b06e-afb706ffef79

import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Theorems.hex_ea.hex_58.Thm_O3_Stage3Anchor_hasDerivAt_objectiveLine
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
open O3.Stage3Anchor
namespace O3.Stage3Anchor
theorem _root_.solution {d : ℕ} {p L : ℝ}
    {f : Vec d → ℝ} {grad : Vec d → Vec d}
    (hgrad : IsCoordinateGradient f grad) (x y : Vec d) (t : ℝ) :
    HasDerivAt (smoothPathRemainder p L f grad x y)
      (smoothPathRemainderDeriv p L grad x y t) t := by
  let h := y - x
  have hf := hasDerivAt_objectiveLine hgrad x y t
  have hlinear : HasDerivAt (fun s : ℝ ↦ s * pairing (grad x) h)
      (pairing (grad x) h) t := by
    simpa [id_eq] using (hasDerivAt_id t).mul_const (pairing (grad x) h)
  have hquadRaw := (((hasDerivAt_id t).pow 2).const_mul (L / 2)).mul_const
    ((lpNorm p h) ^ (2 : ℕ))
  have hquad : HasDerivAt
      (fun s : ℝ ↦ (L / 2) * s ^ (2 : ℕ) * (lpNorm p h) ^ (2 : ℕ))
      (L * t * (lpNorm p h) ^ (2 : ℕ)) t := by
    simp [id_eq] at hquadRaw
    have heq : (L / 2) * (2 * t) * (lpNorm p h) ^ (2 : ℕ) =
        L * t * (lpNorm p h) ^ (2 : ℕ) := by ring
    rw [← heq]
    exact hquadRaw
  exact (hf.sub hlinear).sub hquad
end O3.Stage3Anchor
