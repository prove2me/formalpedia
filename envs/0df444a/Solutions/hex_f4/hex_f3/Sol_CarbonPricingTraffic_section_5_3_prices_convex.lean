-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_prices_convex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:39:37.414242+00:00
-- url     : https://prove2.me/submissions/e704782b-f977-4bbb-930e-ecc682d11fe0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme
import Theorems.hex_84.hex_c3.Thm_CarbonPricingTraffic_lemma_4_1_value_function
import Theorems.hex_0c.hex_f1.Thm_CarbonPricingTraffic_section_5_3_prices_dual_maximizers

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip)
    (B : ℝ) (hB : 0 ≤ B) (hfeas : ∃ x ∈ N.feasible, N.G1 g0 x ≤ B) :
    Convex ℝ {t : ℝ | 0 ≤ t ∧ N.IsMarketEqPrice τ g0 B t} := by
  have hdual := section_5_3_prices_dual_maximizers N τ Φ hΦ g0 hg0 B hB hfeas
  obtain ⟨hconc, -, -⟩ := lemma_4_1_value_function N τ Φ hΦ g0 hg0
  simp only at hdual hconc
  set v : ℝ → ℝ := fun s => sInf ((fun y => Φ y + s * N.G1 g0 y) '' N.feasible) with hv
  intro a ha b hb p q hp hq hpq
  have hab : 0 ≤ p * a + q * b := by
    have := mul_nonneg hp ha.1; have := mul_nonneg hq hb.1; linarith
  refine ⟨by simpa [smul_eq_mul] using hab, ?_⟩
  rw [smul_eq_mul, smul_eq_mul]
  refine (hdual _ hab).2 fun s hs => ?_
  have h1 := (hdual a ha.1).1 ha.2 s hs
  have h2 := (hdual b hb.1).1 hb.2 s hs
  have hc := hconc.2 (Set.mem_Ici.2 ha.1) (Set.mem_Ici.2 hb.1) hp hq hpq
  simp only [smul_eq_mul, hv] at hc
  have k1 := mul_le_mul_of_nonneg_left h1 hp
  have k2 := mul_le_mul_of_nonneg_left h2 hq
  have hq' : q = 1 - p := by linarith
  subst hq'
  nlinarith [k1, k2, hc]
