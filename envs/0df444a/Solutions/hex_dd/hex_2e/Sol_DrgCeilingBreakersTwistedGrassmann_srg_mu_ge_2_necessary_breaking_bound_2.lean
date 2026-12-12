-- Prove2me | solution 2 for DrgCeilingBreakersTwistedGrassmann.srg_mu_ge_2_necessary_breaking_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:06:47.655435+00:00
-- url     : https://prove2.me/submissions/9bd7b4fe-076e-4a0c-a55c-6fe5c43033a4

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S
import Theorems.hex_05.hex_13.Thm_DrgCeilingBreakersTwistedGrassmann_mul_nonneg_of_nonneg

open DrgCeilingBreakersTwistedGrassmann

theorem solution (v k lam mu : Int)
    (hv : v ≥ 5) (hk : k ≥ 3) (hmu : mu ≥ 2) (hlam_nonneg : lam ≥ 0) :
    -- If lam <= 2, then parabola margin numerator is strictly positive for ALL mu >= 2!
    (lam ≤ 2 → parabolaMarginNum v k lam mu > 0) ∧
    -- Specifically at mu = 2, breaking requires lam^2 >= 9 (i.e. lam >= 3)!
    (parabolaMarginNum v k lam 2 < 0 → lam ≥ 3) := by
  unfold parabolaMarginNum
  constructor
  · intro hlam
    have hlam2 : lam * lam ≤ 4 := by
      by_cases h0 : lam = 0
      · subst h0; omega
      · by_cases h1 : lam = 1
        · subst h1; omega
        · have h2 : lam = 2 := by omega
          subst h2; omega
    have hkm : 2 * k * (mu - 2) ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
    have hinner : 2 * k * (mu - 2) + 4 * mu - lam * lam ≥ 4 * mu - 4 := by omega
    have hprod : v * (2 * k * (mu - 2) + 4 * mu - lam * lam) ≥ 5 * (4 * mu - 4) := by
      have h1 : (v - 5) * (2 * k * (mu - 2) + 4 * mu - lam * lam) ≥ 0 :=
        mul_nonneg_of_nonneg (by omega) (by omega)
      have h2 : (v - 5) * (2 * k * (mu - 2) + 4 * mu - lam * lam) =
          v * (2 * k * (mu - 2) + 4 * mu - lam * lam) - 5 * (2 * k * (mu - 2) + 4 * mu - lam * lam) := by grind
      omega
    omega
  · intro hneg
    by_cases hle : lam ≤ 2
    · have hlam2 : lam * lam ≤ 4 := by
        by_cases h0 : lam = 0
        · subst h0; omega
        · by_cases h1 : lam = 1
          · subst h1; omega
          · have h2 : lam = 2 := by omega
            subst h2; omega
      have h3 : 2 * k * (2 - 2) + 4 * 2 - lam * lam = 8 - lam * lam := by grind
      rw [h3] at hneg
      have h1 : (v - 5) * (8 - lam * lam) ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
      have h2 : (v - 5) * (8 - lam * lam) = v * (8 - lam * lam) - 5 * (8 - lam * lam) := by grind
      omega
    · omega
