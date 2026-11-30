-- Prove2me | solution 1 for V7.upperModelGuard_of_scale_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:17:52.8329+00:00
-- url     : https://prove2.me/submissions/0aee4e42-aceb-40e1-af60-4075c067ede6

import Definitions.hex_42.hex_c2.Def_V7_Proofs_Shared
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_47.hex_89.Def_V7_Proofs_GuardAdapters
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_f9.hex_5a.Thm_O3_Stage3Anchor_smooth_descent_lp
import Theorems.hex_f8.hex_95.Thm_O3_holderConjugate_conjugateExponent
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
open V7
namespace V7
theorem _root_.solution {p L M : ℝ} (hp : 1 < p)
    (inst : PositiveInstance p d x0) (hLM : L ≤ M) (hL : inst.L = L)
    (x y : Point d) : UpperModelGuard p M inst.oracle x y := by
  subst L
  have hdes := O3.Stage3Anchor.smooth_descent_lp hp
    (O3.holderConjugate_conjugateExponent hp)
    inst.coordinateGradient inst.smooth x y
  have hsq : 0 ≤ (lpNorm p (y - x)) ^ (2 : ℕ) := sq_nonneg _
  dsimp only [UpperModelGuard]
  nlinarith
end V7
