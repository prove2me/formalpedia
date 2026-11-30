-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.rate_power_implication
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:53:13.036937+00:00
-- url     : https://prove2.me/submissions/e49790f9-669d-4717-a890-e599eeb102c7

import Definitions.hex_37.hex_5b.Def_V7_Proofs_Stage5AboveTwoLowerS5F_UnitInstance
import Definitions.hex_74.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5F_RateAlgebra
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_c8.hex_3b.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_succ
import Theorems.hex_95.hex_54.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_zero
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply
attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_succ
attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_zero



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution {p T A K eps : ℝ}
    (hp : 2 < p) (hT : 0 < T) (hA : 0 < A) (hK : 0 < K) (heps : 0 < eps)
    (hpower : T < (A / (K * eps)) ^ (p / (p + 2))) :
    eps < A / (K * T ^ (1 + 2 / p)) := by
  let alpha := p / (p + 2)
  let gamma := (p + 2) / p
  have halpha : 0 < alpha := by dsimp [alpha]; positivity
  have hgamma : 0 < gamma := by dsimp [gamma]; positivity
  have hbase : 0 < A / (K * eps) := div_pos hA (mul_pos hK heps)
  have hpow := Real.rpow_lt_rpow hT.le hpower hgamma
  have halphagamma : alpha * gamma = 1 := by
    dsimp [alpha, gamma]
    field_simp
  have hgammaEq : gamma = 1 + 2 / p := by
    dsimp [gamma]
    field_simp
  rw [← Real.rpow_mul hbase.le, halphagamma, Real.rpow_one, hgammaEq] at hpow
  have hTpow : 0 < T ^ (1 + 2 / p) := Real.rpow_pos_of_pos hT _
  rw [lt_div_iff₀ (mul_pos hK hTpow)]
  rw [div_eq_mul_inv] at hpow
  have hden : 0 < K * eps := mul_pos hK heps
  have := mul_lt_mul_of_pos_left hpow hden
  field_simp [hK.ne', heps.ne'] at this
  have hgammaEq' : (p + 2) / p = 1 + 2 / p := by
    simpa [gamma] using hgammaEq
  rw [hgammaEq'] at this
  calc
    eps * (K * T ^ (1 + 2 / p)) = K * eps * T ^ (1 + 2 / p) := by ring
    _ < A := this
end V7.Stage5AboveTwoLowerS5F
