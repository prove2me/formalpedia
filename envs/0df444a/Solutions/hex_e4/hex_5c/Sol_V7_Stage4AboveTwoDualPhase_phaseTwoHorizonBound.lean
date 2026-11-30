-- Prove2me | solution 1 for V7.Stage4AboveTwoDualPhase.phaseTwoHorizonBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:29:18.814396+00:00
-- url     : https://prove2.me/submissions/419096ae-d935-485d-9f7d-8fc691de4557

import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Definitions.hex_c0.hex_ee.Def_V7_Proofs_Stage4AboveTwoDualPhase_PhaseBounds
import Theorems.hex_a4.hex_01.Thm_V7_Stage4AboveTwoDualPhase_conjugate_budget_identity
import Theorems.hex_1d.hex_9f.Thm_V7_Stage4AboveTwoDualPhase_phaseTwoEnergyBound
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_6b.hex_d5.Thm_V7_Stage4AboveTwo_conjugate_pos
import Theorems.hex_da.hex_7b.Thm_V7_Stage4AboveTwo_growthConstant_pos
import Theorems.hex_18.hex_74.Thm_V7_Stage4AboveTwo_jpConstant_pos
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


section
set_option autoImplicit true
namespace V7.Stage4AboveTwoDualPhase
private theorem horizon_power_bound {H delta beta rho : ℝ}
    (hH : 0 < H) (hdelta : 0 < delta)
    (_hbeta : 0 < beta) (hrho : 0 < rho) (hprod : beta * rho = 1) :
    let n := Nat.ceil ((H / delta) ^ beta)
    1 ≤ n ∧ H / (n : ℝ) ^ rho ≤ delta := by
  dsimp only
  let x : ℝ := (H / delta) ^ beta
  have hx : 0 < x := Real.rpow_pos_of_pos (div_pos hH hdelta) _
  have hn : 1 ≤ Nat.ceil x := Nat.ceil_pos.mpr hx
  have hceil : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
  have hnreal : 0 < (Nat.ceil x : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hpow := Real.rpow_le_rpow hx.le hceil hrho.le
  have hxpow : x ^ rho = H / delta := by
    dsimp [x]
    rw [← Real.rpow_mul (div_pos hH hdelta).le, hprod, Real.rpow_one]
  rw [hxpow] at hpow
  have hnpow : 0 < (Nat.ceil x : ℝ) ^ rho :=
    Real.rpow_pos_of_pos hnreal _
  constructor
  · exact hn
  · rw [div_le_iff₀ hnpow]
    have := mul_le_mul_of_nonneg_right hpow hdelta.le
    field_simp [hdelta.ne'] at this
    nlinarith
private lemma eta_power_identity (p : ℝ) (hp : 2 < p) (delta : ℝ)
    (hdelta : 0 < delta) :
    (delta ^ (conjugateExponent p) / conjugateExponent p) ^
        (1 + aboveBudgetExponent p) =
      delta ^ (2 : ℝ) /
        (conjugateExponent p) ^ (1 + aboveBudgetExponent p) := by
  have hq : 0 < conjugateExponent p := Stage4AboveTwo.conjugate_pos hp
  rw [Real.div_rpow (Real.rpow_nonneg hdelta.le _) hq.le]
  rw [← Real.rpow_mul hdelta.le, conjugate_budget_identity hp]
end V7.Stage4AboveTwoDualPhase
namespace V7
end V7
end

set_option autoImplicit true
open V7 V7.Stage4AboveTwoDualPhase
namespace V7.Stage4AboveTwoDualPhase
theorem _root_.solution (p : ℝ) (hp : 2 < p) (delta : ℝ)
    (hdelta : 0 < delta)
    (n : ℕ)
    (hn : n = Nat.ceil ((aboveJp p / delta) ^ (p / (p + 2))))
    (data : AboveDualPhaseData p d n)
    (hass : AboveDualPhaseAssumptions data)
    (hgap0 : data.oracle.value (data.q 0) -
      sInf (Set.range data.oracle.value) ≤ delta)
    (hu : data.u = plateauU p
      (delta ^ (conjugateExponent p) / conjugateExponent p) n)
    (hdw : data.dw = plateauDw p
      (delta ^ (conjugateExponent p) / conjugateExponent p) n) :
    aboveHstar p (data.oracle.gradient (data.q n)) ≤
        delta ^ (conjugateExponent p) / conjugateExponent p ∧
      lpNorm (conjugateExponent p)
        (data.oracle.gradient (data.q n)) ≤ delta := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p + 2 := by linarith
  have hq : 0 < conjugateExponent p := Stage4AboveTwo.conjugate_pos hp
  let eta := delta ^ (conjugateExponent p) / conjugateExponent p
  have heta : 0 < eta := div_pos (Real.rpow_pos_of_pos hdelta _) hq
  have hc := Stage4AboveTwo.growthConstant_pos hp
  have ha : 0 < eta ^ aboveBudgetExponent p :=
    Real.rpow_pos_of_pos heta _
  have hhor := horizon_power_bound
    (Stage4AboveTwo.jpConstant_pos hp) hdelta
    (div_pos hp0 hp2) (div_pos hp2 hp0)
    (by field_simp [hp0.ne', hp2.ne'])
  rw [← hn] at hhor
  dsimp only at hhor
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hhor.1)
  have hnpow : 0 < (n : ℝ) ^ ((p + 2) / p) :=
    Real.rpow_pos_of_pos hnpos _
  have henergy := phaseTwoEnergyBound p hp n hhor.1 delta hdelta
    data hass hgap0 hu hdw
  have hetaPower := eta_power_identity p hp delta hdelta
  change eta ^ (1 + aboveBudgetExponent p) =
      delta ^ (2 : ℝ) /
        (conjugateExponent p) ^ (1 + aboveBudgetExponent p) at hetaPower
  have hJ : aboveJp p ≤ delta * (n : ℝ) ^ ((p + 2) / p) := by
    exact (div_le_iff₀ hnpow).mp hhor.2
  have htwodelta :
      2 * delta ≤
        aboveGrowthConstant p * eta ^ (1 + aboveBudgetExponent p) *
          (n : ℝ) ^ ((p + 2) / p) := by
    have hmul := mul_le_mul_of_nonneg_left hJ
      (show 0 ≤ aboveGrowthConstant p * eta ^
        (1 + aboveBudgetExponent p) / delta by positivity)
    have hident :
        (aboveGrowthConstant p * eta ^ (1 + aboveBudgetExponent p) / delta) *
            aboveJp p = 2 * delta := by
      rw [hetaPower]
      unfold aboveJp
      field_simp [hdelta.ne', hc.ne',
        (Real.rpow_pos_of_pos hq _).ne']
      rw [show delta ^ (2 : ℝ) = delta ^ (2 : ℕ) by norm_num]
    rw [hident] at hmul
    calc
      2 * delta ≤
          (aboveGrowthConstant p * eta ^ (1 + aboveBudgetExponent p) / delta) *
            (delta * (n : ℝ) ^ ((p + 2) / p)) := hmul
      _ = aboveGrowthConstant p * eta ^ (1 + aboveBudgetExponent p) *
            (n : ℝ) ^ ((p + 2) / p) := by field_simp [hdelta.ne']
  have hfirst :
      delta /
        (aboveGrowthConstant p * eta ^ aboveBudgetExponent p *
          (n : ℝ) ^ ((p + 2) / p)) ≤ eta / 2 := by
    have hden : 0 < aboveGrowthConstant p * eta ^ aboveBudgetExponent p *
        (n : ℝ) ^ ((p + 2) / p) := by positivity
    rw [div_le_iff₀ hden]
    have hetaSplit : eta ^ (1 + aboveBudgetExponent p) =
        eta * eta ^ aboveBudgetExponent p := by
      rw [Real.rpow_add heta]
      simp
    rw [hetaSplit] at htwodelta
    nlinarith
  have hestar : aboveHstar p (data.oracle.gradient (data.q n)) ≤ eta := by
    refine le_trans henergy ?_
    change delta /
        (aboveGrowthConstant p * eta ^ aboveBudgetExponent p *
          (n : ℝ) ^ ((p + 2) / p)) + eta / 2 ≤ eta
    linarith
  constructor
  · simpa [eta] using hestar
  · have hnorm : 0 ≤ lpNorm (conjugateExponent p)
        (data.oracle.gradient (data.q n)) := O3.lpNorm_nonneg _ _
    have hrpow :
        (lpNorm (conjugateExponent p)
          (data.oracle.gradient (data.q n))) ^ (conjugateExponent p) ≤
          delta ^ (conjugateExponent p) := by
      unfold aboveHstar at hestar
      dsimp [eta] at hestar
      have := mul_le_mul_of_nonneg_left hestar hq.le
      field_simp [hq.ne'] at this
      exact this
    exact (Real.rpow_le_rpow_iff hnorm hdelta.le hq).mp hrpow
end V7.Stage4AboveTwoDualPhase
