-- Prove2me | solution 1 for O3.Stage2RouteA.hasDerivAt_linePower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:33:53.005214+00:00
-- url     : https://prove2.me/submissions/2073511f-883d-4b82-960d-a0b823257072

import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_63.hex_07.Def_O3_Stage2RouteA
import Theorems.hex_2f.hex_07.Thm_O3_Stage2RouteA_hasDerivAt_abs_affine_rpow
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
open scoped BigOperators
open O3 O3.Stage2RouteA
namespace O3.Stage2RouteA
theorem _root_.solution {p : ℝ} (hp : 1 < p) {d : ℕ}
    (x h : Point d) (t : ℝ) :
    HasDerivAt (linePower p x h) (linePowerDerivative p x h t) t := by
  classical
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ i : Fin d, |x i + s * h i| ^ p)
      (∑ i : Fin d, p * |x i + t * h i| ^ (p - 2) * (x i + t * h i) * h i) t := by
    exact HasDerivAt.fun_sum (fun i _ ↦ hasDerivAt_abs_affine_rpow hp)
  convert hsum using 1 <;>
    first
    | rfl
    | simp only [linePowerDerivative, pairing, powerDualityMap,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
end O3.Stage2RouteA
