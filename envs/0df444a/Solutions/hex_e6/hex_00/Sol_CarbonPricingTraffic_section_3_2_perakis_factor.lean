-- Prove2me | solution 1 for CarbonPricingTraffic.section_3_2_perakis_factor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:15:03.290637+00:00
-- url     : https://prove2.me/submissions/a0b3856c-dcef-42dc-95e8-55e37bff635a

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_92.hex_6f.Thm_CarbonPricingTraffic_corollary_3_2
import Theorems.hex_16.hex_09.Thm_CarbonPricingTraffic_lemma_3_2

open CarbonPricingTraffic in
theorem solution (A γ : ℝ) (hA : 1 ≤ A) (hγ : 1 ≤ γ) :
    implementabilityFactor (fun N c => (∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → ∀ ip, 0 ≤ c x ip) ∧
      ∃ Jc : N.Flow → N.Flow →L[ℝ] N.Flow,
        (∀ x : N.Flow, (∀ ip, 0 ≤ x ip) →
          HasFDerivWithinAt c (Jc x) {z : N.Flow | ∀ ip, 0 ≤ z ip} x) ∧
        ContinuousOn Jc {z : N.Flow | ∀ ip, 0 ≤ z ip} ∧
        (∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → ∀ v : N.Flow, v ≠ 0 → 0 < ∑ ip, v ip * Jc x v ip) ∧
        (∀ x y : N.Flow, (∀ ip, 0 ≤ x ip) → (∀ ip, 0 ≤ y ip) → ∀ v : N.Flow,
          ∑ ip, v ip * Jc x v ip ≤ A * ∑ ip, v ip * Jc y v ip) ∧
        (∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → ∀ u v : N.Flow,
          (∑ ip, u ip * Jc x v ip) ^ 2 ≤
            γ ^ 2 * (∑ ip, u ip * Jc x u ip) * (∑ ip, v ip * Jc x v ip))) ≤
      ENNReal.ofReal (if γ ^ 2 ≤ 2 / A then 4 / (4 - γ ^ 2 * A) else γ ^ 2 * A ^ 2 - 2 * (A - 1)) := by
  refine le_trans (corollary_3_2 _ ?_) ?_
  · rintro N c ⟨hnn, Jc, hderiv, -, -, -, -⟩
    refine ⟨fun x hx => ?_, fun x hx ip => hnn x hx.1 ip⟩
    exact ((hderiv x hx.1).continuousWithinAt).mono fun z hz => hz.1
  · unfold smoothnessBound
    refine iSup_le fun N => iSup_le fun c => iSup_le fun hc => ?_
    obtain ⟨hnn, Jc, hderiv, hcont, hpd, hnonlin, hasym⟩ := hc
    obtain ⟨hsm, heq⟩ := lemma_3_2 N c Jc hderiv hcont hnn hpd A γ hA hγ hnonlin hasym
    exact iInf_le_of_le _ (iInf_le_of_le _ (iInf_le_of_le hsm (le_of_eq (by rw [heq]))))
