-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.signed_prod_seamColumnScale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:33:24.95755+00:00
-- url     : https://prove2.me/submissions/8375bef2-2871-4c5e-a14f-4dca8ff0a33b

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Theorems.hex_e7.hex_54.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamBlockRotate_sign
import Theorems.hex_3d.hex_5e.Thm_ColomboGeneralK2_Odd_FanMinorWindow_prod_seamColumnScale

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D)
    (hq0 : 0 < W.q) (hq : W.q ≤ m - 1) :
    ((Equiv.Perm.sign W.seamBlockRotate : ℤˣ) : ℝ) *
        (∏ t : Fin W.q, W.seamColumnScale hq0 t) =
      ∏ t : Fin W.q, W.seamPositiveScale hq0 t := by
  rw [W.seamBlockRotate_sign, W.prod_seamColumnScale hq0 hq]
  rw [← mul_assoc, ← pow_add]
  have hexp : (W.q - 1) * W.ell + W.b * (W.q - 1) =
      (W.q - 1) * W.q := by
    change 0 < W.ell + W.b at hq0
    change (W.ell + W.b - 1) * W.ell + W.b * (W.ell + W.b - 1) =
      (W.ell + W.b - 1) * (W.ell + W.b)
    ring
  rw [hexp, (by
    have heven : Even ((W.q - 1) * W.q) := by
      rw [Nat.mul_comm]
      exact Nat.even_mul_pred_self W.q
    exact heven.neg_one_pow : (-1 : ℝ) ^ ((W.q - 1) * W.q) = 1), one_mul]
end ColomboGeneralK2.Odd.FanMinorWindow
