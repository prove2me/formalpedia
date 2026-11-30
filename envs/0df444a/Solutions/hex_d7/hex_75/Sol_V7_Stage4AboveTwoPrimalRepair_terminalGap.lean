-- Prove2me | solution 1 for V7.Stage4AboveTwoPrimalRepair.terminalGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:41.187474+00:00
-- url     : https://prove2.me/submissions/3f4de954-e27a-4231-a88a-54b943ac313e

import Definitions.hex_89.hex_91.Def_V7_Proofs_Stage4AboveTwo_PrimalResidual
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_59.hex_dd.Def_V7_Proofs_Stage4AboveTwoPrimalRepair_PrimalEnergy
import Theorems.hex_6d.hex_0b.Thm_V7_Stage4AboveTwoPrimalRepair_primalPotential_le
import Theorems.hex_02.hex_6f.Thm_V7_Stage4AboveTwoPrimalRepair_primalResidual_lower
import Theorems.hex_12.hex_1e.Thm_V7_Stage4AboveTwoPrimalRepair_primalPotential_identity
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_f8.hex_95.Thm_O3_holderConjugate_conjugateExponent
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_84.hex_1e.Thm_O3_pairing_le_lpNorm_mul
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


section
set_option autoImplicit true
namespace V7.Stage4AboveTwoPrimalRepair
private lemma weight_pos_on_horizon (n : ℕ) (u dw : ScalarSeq)
    (alpha c b : ScalarMatrix)
    (hcoeff : AboveCoefficientAssumptions n u dw alpha c b) :
    ∀ k ≤ n, 0 < u k := by
  rcases hcoeff with
    ⟨hu0, hun, hdwn, hc00, hb00, hweights, hcstep, hrows, hsupp, hbrows⟩
  intro k hk
  by_cases hk0 : k = 0
  · simpa [hk0] using hu0
  by_cases hkn : k < n
  · exact (hweights k hkn).1
  · have hkeq : k = n := by omega
    rw [hkeq, hun]
    exact (hweights (n - 1) (by omega)).1
private lemma fenchel_upper {p : ℝ} (hp : 2 < p) (s x : Point d) :
    pairing s x - aboveH p x ≤ aboveHstar p s := by
  have hholder := O3.pairing_le_lpNorm_mul
    (O3.holderConjugate_conjugateExponent (by linarith : 1 < p)).symm s x
  have hyoung := Real.young_inequality_of_nonneg
    (O3.lpNorm_nonneg (conjugateExponent p) s) (O3.lpNorm_nonneg p x)
    (O3.holderConjugate_conjugateExponent (by linarith : 1 < p)).symm
  unfold aboveH aboveHstar
  calc
    pairing s x - 1 / p * lpNorm p x ^ p ≤
        (lpNorm (conjugateExponent p) s ^ conjugateExponent p /
          conjugateExponent p + lpNorm p x ^ p / p) -
          1 / p * lpNorm p x ^ p := by linarith
    _ = 1 / conjugateExponent p *
        lpNorm (conjugateExponent p) s ^ conjugateExponent p := by ring
end V7.Stage4AboveTwoPrimalRepair
namespace V7
end V7
end

set_option autoImplicit true
open V7 V7.Stage4AboveTwoPrimalRepair
namespace V7.Stage4AboveTwoPrimalRepair
theorem _root_.solution :
    ∀ (p : ℝ), 2 < p → ∀ (d n : ℕ) (data : AbovePrimalPhaseData p d n),
      AbovePrimalPhaseAssumptions data → ∀ z,
      data.oracle.value z = data.fstar →
      data.oracle.value (data.x n) - data.fstar ≤
        (aboveH p z + aboveErrorSum p n data.u data.dw) / data.u n := by
  intro p hp d n data hass z hz
  have hpot := primalPotential_le p hp n data hass z
  have hid := primalPotential_identity p hp n data hass z
  rcases hass with
    ⟨hdyn, hconv, hgrad, hfstar, hmin, hcoeff,
      hs0, hv0, hx0, hstep, htrace, hlen, hqueried⟩
  have hres := primalResidual_lower p hp n data hcoeff
  have hfenchel := fenchel_upper hp (data.s n) z
  have hunpos : 0 < data.u n :=
    weight_pos_on_horizon n data.u data.dw data.alpha data.c data.b
      hcoeff n (by omega)
  have hscaled : data.u n *
      (data.oracle.value (data.x n) - data.oracle.value z) ≤
      aboveH p z + aboveErrorSum p n data.u data.dw := by
    rw [hid] at hpot
    linarith
  rw [← hz]
  exact (le_div_iff₀ hunpos).2 (by simpa [mul_comm] using hscaled)
end V7.Stage4AboveTwoPrimalRepair
