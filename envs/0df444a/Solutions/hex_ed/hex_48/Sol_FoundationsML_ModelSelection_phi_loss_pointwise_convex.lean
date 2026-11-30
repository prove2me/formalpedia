-- Prove2me | solution 1 for FoundationsML.ModelSelection.phi_loss_pointwise_convex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:43:20.592061+00:00
-- url     : https://prove2.me/submissions/12d34fb2-0042-4d3b-8604-6b988e39773e

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

open FoundationsML.ModelSelection in
theorem solution {X : Type*} (η : X → ℝ) (Φ : ℝ → ℝ) (hΦconv : ConvexOn ℝ Set.univ Φ)
    (x : X) (hη : η x ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (fun u => PhiLossPointwise η Φ x u) := by
  obtain ⟨h0, h1⟩ := hη
  refine ⟨convex_univ, fun a _ b _ p q hp hq hpq => ?_⟩
  have c1 := hΦconv.2 (Set.mem_univ (-a)) (Set.mem_univ (-b)) hp hq hpq
  have c2 := hΦconv.2 (Set.mem_univ a) (Set.mem_univ b) hp hq hpq
  simp only [smul_eq_mul] at c1 c2 ⊢
  have e : -(p * a + q * b) = p * -a + q * -b := by ring
  simp only [PhiLossPointwise, e]
  have d1 := mul_le_mul_of_nonneg_left c1 h0
  have d2 := mul_le_mul_of_nonneg_left c2 (sub_nonneg.mpr h1)
  nlinarith [d1, d2]
