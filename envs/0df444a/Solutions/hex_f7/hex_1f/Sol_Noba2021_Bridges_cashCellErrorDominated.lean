-- Prove2me | solution 1 for Noba2021.Bridges.cashCellErrorDominated
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:23:37.46247+00:00
-- url     : https://prove2.me/submissions/cc81d2d8-0b5a-4b8e-a174-8742ab192613

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Mathlib
open MeasureTheory Set Filter Noba2021
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (β : ℝ) (hβ : 1≤β) (hw : Slopes w β)
    (y l r : ℝ) (hl : 0≤l) (hr : 0≤r) :
    |w y-w (y+l-r)+l-β*r| ≤ 2*β*(l+r) := by
  have hb : 0≤β := zero_le_one.trans hβ
  have H := (Noba2021.Bridges.controlSlopeConsequences w β hb hw).1 y (y+l-r)
  have he : |y-(y+l-r)|=|l-r| := by rw [show y-(y+l-r)=-(l-r) by ring,abs_neg]
  rw [he] at H
  have hD : |l-r|≤l+r := by
    have H := abs_sub l r
    rwa [abs_of_nonneg hl,abs_of_nonneg hr] at H
  have H' := H.trans (mul_le_mul_of_nonneg_left hD hb)
  have hC : |l-β*r|≤β*(l+r) := by
    have HD := abs_sub l (β*r)
    rw [abs_of_nonneg hl,abs_of_nonneg (mul_nonneg hb hr)] at HD
    exact HD.trans (by nlinarith [mul_le_mul_of_nonneg_right hβ hl])
  rw [show w y-w (y+l-r)+l-β*r=(w y-w (y+l-r))+(l-β*r) by ring]
  exact (abs_add_le ..).trans ((add_le_add H' hC).trans_eq (by ring))
