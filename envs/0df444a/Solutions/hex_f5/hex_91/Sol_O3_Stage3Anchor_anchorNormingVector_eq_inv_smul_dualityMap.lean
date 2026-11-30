-- Prove2me | solution 1 for O3.Stage3Anchor.anchorNormingVector_eq_inv_smul_dualityMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:40:35.373856+00:00
-- url     : https://prove2.me/submissions/ea0b46ae-538d-4502-9647-5c6f9c99ed6a

import Definitions.hex_15.hex_ca.Def_O3_Anchor
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
import Theorems.hex_22.hex_d4.Thm_O3_Stage3Anchor_sign_mul_abs_rpow_sub_one
import Theorems.hex_5b.hex_59.Thm_O3_Stage3Anchor_inv_rpow_anchor_coefficient
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_27.hex_ba.Thm_O3_lpNorm_pos_of_ne_zero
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
theorem _root_.solution {q : ℝ} (hq : 1 < q)
    {d : ℕ} (g : Vec d) (hg : g ≠ 0) :
    anchorNormingVector q g = (lpNorm q g)⁻¹ • dualityMap q g := by
  have hn : 0 < lpNorm q g := lpNorm_pos_of_ne_zero hg
  rw [dualityMap, if_neg hn.ne']
  funext i
  simp only [anchorNormingVector, Pi.smul_apply, smul_eq_mul]
  rw [sign_mul_abs_rpow_sub_one hq]
  have hc : ((lpNorm q g) ^ (q - 1))⁻¹ =
      (lpNorm q g)⁻¹ * (lpNorm q g) ^ (2 - q) := by
    simpa [one_div] using inv_rpow_anchor_coefficient (q := q) hn
  rw [div_eq_mul_inv, hc]
  ring
end O3.Stage3Anchor
