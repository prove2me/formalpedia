-- Prove2me | solution 1 for O3.Stage3Anchor.hasDerivAt_objectiveLine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:19.491976+00:00
-- url     : https://prove2.me/submissions/f3f68a9e-6425-47ca-ba22-43a68c54a8d1

import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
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
theorem _root_.solution {d : ℕ} {f : Vec d → ℝ}
    {grad : Vec d → Vec d} (hgrad : IsCoordinateGradient f grad)
    (x y : Vec d) (t : ℝ) :
    HasDerivAt (objectiveLine f x y)
      (pairing (grad (AffineMap.lineMap x y t)) (y - x)) t := by
  have hf := (hgrad (AffineMap.lineMap x y t)).1.hasFDerivAt
  have hline := AffineMap.hasDerivAt_lineMap
    (a := x) (b := y) (x := t)
  have hcomp := hf.comp t hline.hasFDerivAt
  have hscalar := hcomp.hasDerivAt
  have hderivEq :
      ((fderiv ℝ f (AffineMap.lineMap x y t) ∘SL
          ContinuousLinearMap.toSpanSingleton ℝ (y - x)) 1) =
        pairing (grad (AffineMap.lineMap x y t)) (y - x) := by
    simpa using (hgrad (AffineMap.lineMap x y t)).2 (y - x)
  have hs := hscalar.congr_deriv hderivEq
  change HasDerivAt (f ∘ AffineMap.lineMap x y)
    (pairing (grad (AffineMap.lineMap x y t)) (y - x)) t
  exact hs
end O3.Stage3Anchor
