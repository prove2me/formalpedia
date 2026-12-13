-- Prove2me | solution 1 for KLP2012.Bridges.erlangNumericCriteria
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:30:23.179326+00:00
-- url     : https://prove2.me/submissions/c3f49b87-17e0-43d0-886d-ee1956f296d8

import Mathlib
import Theorems.hex_7d.hex_fb.Thm_KLP2012_Bridges_erlangExpBounds
import Theorems.hex_e9.hex_29.Thm_KLP2012_Bridges_erlangPositiveCurvatureCertificate
open Set
noncomputable section
set_option autoImplicit false

theorem solution
    (A B C u v : ℝ)
    (hA : A ∈ Icc (0.0119619:ℝ) 0.0119621) (hB : B ≤ (0.0011267:ℝ))
    (hC : C ∈ Icc (0.0007156:ℝ) 0.0007158)
    (hu : u ∈ Icc (1.4277217:ℝ) 1.4277220)
    (hv : v ∈ Icc (0.1151322:ℝ) 0.1151324)
    (Q R a b : ℝ)
    (hQ : 0≤Q) (hQ' : Q≤(1.00251:ℝ)) (hR : (1.01823:ℝ)≤R)
    (ha : a≤-(6259/1000:ℝ)) (hb : -(157/10000:ℝ)≤b) :
    (∀ x≥0, 0<A*Real.exp (-u*x)-B+C*Real.exp (v*x)) ∧
    1 < -Q*Real.exp a+R*Real.exp b := by
  obtain ⟨⟨hAlo,hAhi⟩,⟨hClo,hChi⟩,hQexp,hRexp⟩ := KLP2012.Bridges.erlangExpBounds
  have ha0 : 0<A := (by norm_num : 0 < (0.0119619:ℝ)).trans_le hA.1
  have hc0 : 0<C := (by norm_num : 0 < (0.0007156:ℝ)).trans_le hC.1
  let d : ℝ := 3.46
  have hAe0 : (7154/1000000:ℝ) ≤ Real.exp (-u*d) := hAlo.trans (Real.exp_le_exp.mpr (by dsimp [d]; linarith [hu.2]))
  have hAe1 : Real.exp (-u*d) ≤ (7158/1000000:ℝ) :=
    (Real.exp_le_exp.mpr (by dsimp [d]; linarith [hu.1])).trans hAhi
  have hCe0 : (1489/1000:ℝ) ≤ Real.exp (v*d) := hClo.trans (Real.exp_le_exp.mpr (by dsimp [d]; linarith [hv.1]))
  have hCa : (0.0007156:ℝ)*(1489/1000) ≤ C*Real.exp (v*d) := by
    exact mul_le_mul hC.1 hCe0 (by norm_num) hc0.le
  have hAa0 : (0.0119619:ℝ)*(7154/1000000) ≤ A*Real.exp (-u*d) := by
    exact mul_le_mul hA.1 hAe0 (by norm_num) ha0.le
  have hAa1 : A*Real.exp (-u*d) ≤ (0.0119621:ℝ)*(7158/1000000) := by
    exact mul_le_mul hA.2 hAe1 (Real.exp_nonneg _) (by norm_num)
  have hu0 : 0≤u := (by norm_num : 0≤(1.4277217:ℝ)).trans hu.1
  have hv0 : 0≤v := (by norm_num : 0≤(0.1151322:ℝ)).trans hv.1
  have hL := mul_le_mul hu.2 hAa1 (mul_nonneg ha0.le (Real.exp_nonneg _)) (by norm_num : 0≤(1.4277220:ℝ))
  have hR' := mul_le_mul hv.1 hCa (by norm_num : 0≤(0.0007156:ℝ)*(1489/1000)) hv0
  have hcSlope : (1.4277220:ℝ)*(0.0119621*(7158/1000000)) ≤ 0.1151322*(0.0007156*(1489/1000)) := by norm_num
  have hSlope : 0 ≤ -u*(A*Real.exp (-u*d))+v*(C*Real.exp (v*d)) := by
    rw [show -u*(A*Real.exp (-u*d))+v*(C*Real.exp (v*d)) =
      v*(C*Real.exp (v*d))-u*(A*Real.exp (-u*d)) by ring]
    exact sub_nonneg.mpr (hL.trans (hcSlope.trans hR'))
  have hAI : (1+(1.4277217:ℝ)*d)*((0.0119619:ℝ)*(7154/1000000)) ≤
      (1+u*d)*(A*Real.exp (-u*d)) := by
    have ht : 1+(1.4277217:ℝ)*d≤1+u*d := by dsimp [d]; linarith [hu.1]
    exact mul_le_mul ht hAa0 (by norm_num) (add_nonneg zero_le_one (mul_nonneg hu0 (by norm_num [d])))
  have hCI : (1-(0.1151324:ℝ)*d)*((0.0007156:ℝ)*(1489/1000)) ≤
      (1-v*d)*(C*Real.exp (v*d)) := by
    have ht : 1-(0.1151324:ℝ)*d≤1-v*d := by dsimp [d]; linarith [hv.2]
    have h0 : 0≤1-v*d := by dsimp [d]; linarith [hv.2]
    exact mul_le_mul ht hCa (by norm_num) h0
  have hInt : 0 < (1+u*d)*(A*Real.exp (-u*d))+(1-v*d)*(C*Real.exp (v*d))-B := by
    have hn : (0.0011267:ℝ) < (1+(1.4277217:ℝ)*d)*((0.0119619:ℝ)*(7154/1000000))+
      (1-(0.1151324:ℝ)*d)*((0.0007156:ℝ)*(1489/1000)) := by norm_num [d]
    exact sub_pos.mpr (hB.trans_lt (hn.trans_le (add_le_add hAI hCI)))
  refine ⟨KLP2012.Bridges.erlangPositiveCurvatureCertificate A B C u v d ha0.le hc0.le hSlope hInt,?_⟩
  have hQQ : Q*Real.exp a≤(1.00251:ℝ)*(192/100000) :=
    mul_le_mul hQ' ((Real.exp_le_exp.mpr ha).trans hQexp) (Real.exp_nonneg _) (by norm_num)
  have hRP : (1.01823:ℝ)*(9844/10000) ≤ R*Real.exp b :=
    mul_le_mul hR (hRexp.trans (Real.exp_le_exp.mpr hb)) (by norm_num) ((by norm_num : 0≤(1.01823:ℝ)).trans hR)
  have hi : (1:ℝ)+(1.00251:ℝ)*(192/100000) < (1.01823:ℝ)*(9844/10000) := by norm_num
  linarith only [add_le_add_left hQQ 1,hi,hRP]
