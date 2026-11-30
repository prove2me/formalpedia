-- Prove2me | solution 1 for O3.Stage3Anchor.smooth_descent_lp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:40:45.563096+00:00
-- url     : https://prove2.me/submissions/91470c67-1640-4625-a5cb-9ee4ebd86503

import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Theorems.hex_ca.hex_21.Thm_O3_Stage3Anchor_hasDerivAt_smoothPathRemainder
import Theorems.hex_18.hex_4d.Thm_O3_Stage3Anchor_smoothPathRemainderDeriv_nonpos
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
theorem _root_.solution {d : ℕ} {p q L : ℝ}
    {f : Vec d → ℝ} {grad : Vec d → Vec d}
    (hp : 1 < p) (hpq : p.HolderConjugate q)
    (hgrad : IsCoordinateGradient f grad)
    (hsmooth : IsLpSmooth p q L grad) (x y : Vec d) :
    f y ≤ f x + pairing (grad x) (y - x) +
      (L / 2) * (lpNorm p (y - x)) ^ (2 : ℕ) := by
  let F := smoothPathRemainder p L f grad x y
  let F' := smoothPathRemainderDeriv p L grad x y
  have hderiv : ∀ t, HasDerivAt F (F' t) t := by
    intro t
    exact hasDerivAt_smoothPathRemainder hgrad x y t
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun t ↦
    (hderiv t).continuousAt
  have hanti : AntitoneOn F (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hcont.continuousOn
    · intro t ht
      exact (hderiv t).hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa using ht
      exact smoothPathRemainderDeriv_nonpos hp hpq hsmooth x y ht'.1.le
  have hend := hanti (by simp) (by simp) (by norm_num : (0 : ℝ) ≤ 1)
  norm_num [F, F', smoothPathRemainder, objectiveLine,
    AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at hend
  nlinarith
end O3.Stage3Anchor
