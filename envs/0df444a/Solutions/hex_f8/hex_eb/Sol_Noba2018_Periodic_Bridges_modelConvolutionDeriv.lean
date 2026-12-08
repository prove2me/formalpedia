-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.modelConvolutionDeriv
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:57:31.259303+00:00
-- url     : https://prove2.me/submissions/e9a62711-8105-4891-af5c-4556a407e0c0

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_58.hex_81.Thm_Noba2018_Periodic_Bridges_movingConvolutionDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
open Set Filter Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (V f f' : ℝ → ℝ) (b x : ℝ) (hx : x ≠ b)
    (hV : ContinuousOn V (Ici 0)) (hV0 : ∀ t < 0, V t = 0)
    (hd : ∀ t ≥ b, HasDerivAt f (f' t) t) (hcont : ContinuousOn f' (Ici b)) :
    HasDerivAt (convolution f V b) (V (x-b)*f b + convolution f' V b x) x := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · rw [convolution,if_pos hn.le,hV0 _ (sub_neg.2 hn),zero_mul,zero_add]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hn] with y hy
    exact if_pos (show y < b from hy).le
  · rw [convolution,if_neg (not_le_of_gt hp)]
    apply (Noba2018.Periodic.Bridges.movingConvolutionDeriv V f f' b x hp hV hd hcont).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hp] with y hy
    exact if_neg (not_le_of_gt (show b < y from hy))
