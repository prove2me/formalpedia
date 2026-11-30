-- Prove2me | solution 1 for ZCDPtoGDP.Sharp.Aux.g_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:23:26.064283+00:00
-- url     : https://prove2.me/submissions/31cd5491-dd58-4b75-82f8-b4ce90108a46

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis
import Theorems.hex_32.hex_bb.Thm_ZCDPtoGDP_Sharp_Aux_phi_facts

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ZG_PHIg
open ZCDPtoGDP.Sharp

lemma sig_logit (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    Real.sigmoid (Real.log (p / (1 - p))) = p := by
  rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos h0 (by linarith))]
  have : 1 - p ≠ 0 := by linarith
  field_simp; ring

lemma Fg (u : ℝ) : Real.log (stdNormalCDF (gFun u) / (1 - stdNormalCDF (gFun u))) = u := by
  obtain ⟨_, _, h01, _, _, _, hcq, _⟩ := Aux.phi_facts
  have hs : stdNormalCDF (gFun u) = Real.sigmoid u :=
    hcq _ (Real.sigmoid_pos u) (Real.sigmoid_lt_one u)
  apply Real.sigmoid_injective
  rw [sig_logit _ (h01 _).1 (h01 _).2, hs]

lemma g_F (z : ℝ) : gFun (Real.log (stdNormalCDF z / (1 - stdNormalCDF z))) = z := by
  obtain ⟨_, _, h01, _, _, _, _, hqc, _⟩ := Aux.phi_facts
  unfold gFun; rw [sig_logit _ (h01 z).1 (h01 z).2, hqc]

lemma gmono : StrictMono gFun := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hqm, _⟩ := Aux.phi_facts
  intro a b hab
  exact hqm ⟨Real.sigmoid_pos a, Real.sigmoid_lt_one a⟩ ⟨Real.sigmoid_pos b, Real.sigmoid_lt_one b⟩
    (Real.sigmoid_strictMono hab)

lemma gsurj : Function.Surjective gFun := fun z => ⟨_, g_F z⟩

lemma gcont : Continuous gFun := gmono.monotone.continuous_of_surjective gsurj

end ZG_PHIg

open ZCDPtoGDP.Sharp ZG_PHIg in
theorem solution :
    gFun 0 = 0 ∧ (∀ u : ℝ, gFun (-u) = - gFun u) ∧ StrictMono gFun ∧ Continuous gFun ∧
    (∀ u : ℝ, stdNormalCDF (gFun u) = Real.sigmoid u) ∧
    (∀ u : ℝ, HasDerivAt gFun (Real.sigmoid u * (1 - Real.sigmoid u) /
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(gFun u) ^ 2 / 2))) u) ∧
    (∀ z : ℝ, gFun (Real.log (stdNormalCDF z / (1 - stdNormalCDF z))) = z) ∧
    Tendsto gFun atTop atTop := by
  obtain ⟨hd, hsm, h01, hneg, _, _, hcq, hqc, hq1, _, _⟩ := Aux.phi_facts
  have hcg : ∀ u, stdNormalCDF (gFun u) = Real.sigmoid u := fun u =>
    hcq _ (Real.sigmoid_pos u) (Real.sigmoid_lt_one u)
  refine ⟨?_, ?_, gmono, gcont, hcg, ?_, g_F, ?_⟩
  · have h0 : stdNormalCDF 0 = 1 / 2 := by
      have := hneg 0; rw [neg_zero] at this; linarith
    unfold gFun; rw [Real.sigmoid_zero, show (2:ℝ)⁻¹ = 1 / 2 by norm_num, ← h0, hqc]
  · intro u; unfold gFun
    rw [Real.sigmoid_neg, hq1 _ (Real.sigmoid_pos u) (Real.sigmoid_lt_one u)]
  · intro u
    set φ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(gFun u) ^ 2 / 2) with hφ
    have hφpos : 0 < φ := by positivity
    set s := Real.sigmoid u
    have hs0 : 0 < s := Real.sigmoid_pos u
    have hs1 : s < 1 := Real.sigmoid_lt_one u
    have hΦ := hd (gFun u)
    have hΦg : stdNormalCDF (gFun u) = s := hcg u
    -- F z = log Φ z - log (1 - Φ z)
    have hF : HasDerivAt (fun z => Real.log (stdNormalCDF z / (1 - stdNormalCDF z)))
        (φ / (s * (1 - s))) (gFun u) := by
      have h1 : HasDerivAt (fun z => stdNormalCDF z / (1 - stdNormalCDF z))
          ((φ * (1 - s) - s * (-φ)) / (1 - s) ^ 2) (gFun u) := by
        have hd2 : HasDerivAt (fun z => 1 - stdNormalCDF z) (-φ) (gFun u) := by
          have := (hasDerivAt_const (gFun u) (1:ℝ)).sub hΦ
          rw [zero_sub] at this; exact this
        have := hΦ.div hd2 (by rw [hΦg]; linarith)
        rw [hΦg] at this; exact this
      have h2 := h1.log (by rw [hΦg]; exact div_ne_zero hs0.ne' (by linarith))
      convert h2 using 1
      rw [hΦg]; field_simp; ring
    have hinv := HasDerivAt.of_local_left_inverse gcont.continuousAt hF
      (div_ne_zero hφpos.ne' (by nlinarith)) (Eventually.of_forall Fg)
    rw [show s * (1 - s) / φ = (φ / (s * (1 - s)))⁻¹ by rw [inv_div]]
    exact hinv
  · rw [tendsto_atTop_atTop]
    intro b
    exact ⟨_, fun a ha => (g_F b).symm.le.trans (gmono.monotone ha)⟩
