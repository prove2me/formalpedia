-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.steiner_parabola_low_r_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:29:06.874683+00:00
-- url     : https://prove2.me/submissions/bbe23f4f-4f1c-4bc6-b95e-9984ffef3b86

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S
import Theorems.hex_05.hex_13.Thm_DrgCeilingBreakersTwistedGrassmann_mul_nonneg_of_nonneg
import Theorems.hex_00.hex_ac.Thm_DrgCeilingBreakersTwistedGrassmann_mul_pos_of_pos_pos

open DrgCeilingBreakersTwistedGrassmann

theorem solution (K r v : Int)
    (hK : K ≥ 2) (hr_lo : r ≥ K + 1) (hr_hi : r ≤ K * K - 2 * K + 1) (hv : v > K * K) :
    let k := K * (r - 1)
    let lam := (r - 2) + (K - 1) * (K - 1)
    let mu := K * K
    2 * k * (mu - 2) + 4 * mu - lam * lam > 4 ∧
    parabolaMarginNum v k lam mu > 0 := by
  dsimp only [parabolaMarginNum]
  have hK3 : K ≥ 3 := by
    by_cases h2 : K = 2
    · subst h2; omega
    · omega
  have hconc : (r - (K + 1)) * (K * K - 2 * K + 1 - r) ≥ 0 :=
    mul_nonneg_of_nonneg (by omega) (by omega)
  have hlin :
      2 * (K * (r - 1)) * (K * K - 2) + 4 * (K * K) -
        ((r - 2) + (K - 1) * (K - 1)) * ((r - 2) + (K - 1) * (K - 1)) =
      (r - (K + 1)) * (K * K - 2 * K + 1 - r) +
      (2 * (K * K * K) - 3 * (K * K) + K) * (r - (K + 1)) +
      (K * K * K * K + 2 * (K * K * K) - K * K) := by
    grind
  have hKK : K * K ≥ 3 * K := by
    have : (K - 3) * K ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
    have : (K - 3) * K = K * K - 3 * K := by grind
    omega
  have hKKK : K * K * K ≥ 3 * (K * K) := by
    have : (K - 3) * (K * K) ≥ 0 := mul_nonneg_of_nonneg (by omega) (mul_nonneg_of_nonneg (by omega) (by omega))
    have : (K - 3) * (K * K) = K * K * K - 3 * (K * K) := by grind
    omega
  have hKKKK : K * K * K * K ≥ 3 * (K * K * K) := by
    have : (K - 3) * (K * K * K) ≥ 0 :=
      mul_nonneg_of_nonneg (by omega) (mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by omega) (by omega)) (by omega))
    have : (K - 3) * (K * K * K) = K * K * K * K - 3 * (K * K * K) := by grind
    omega
  have hslope : 2 * (K * K * K) - 3 * (K * K) + K > 0 := by omega
  have hterm2 : (2 * (K * K * K) - 3 * (K * K) + K) * (r - (K + 1)) ≥ 0 :=
    mul_nonneg_of_nonneg (by omega) (by omega)
  have hgt4 :
      2 * (K * (r - 1)) * (K * K - 2) + 4 * (K * K) -
        ((r - 2) + (K - 1) * (K - 1)) * ((r - 2) + (K - 1) * (K - 1)) > 4 := by
    rw [hlin]; omega
  refine ⟨hgt4, ?_⟩
  have hvpos : v > 0 := by omega
  have hdiff_pos :
      2 * (K * (r - 1)) * (K * K - 2) + 4 * (K * K) -
        ((r - 2) + (K - 1) * (K - 1)) * ((r - 2) + (K - 1) * (K - 1)) - 4 > 0 := by omega
  have hmul :
      v * (2 * (K * (r - 1)) * (K * K - 2) + 4 * (K * K) -
        ((r - 2) + (K - 1) * (K - 1)) * ((r - 2) + (K - 1) * (K - 1)) - 4) > 0 :=
    mul_pos_of_pos_pos hvpos hdiff_pos
  have hre :
      v * (2 * (K * (r - 1)) * (K * K - 2) + 4 * (K * K) -
        ((r - 2) + (K - 1) * (K - 1)) * ((r - 2) + (K - 1) * (K - 1)) - 4) =
      v * (2 * (K * (r - 1)) * (K * K - 2) + 4 * (K * K) -
        ((r - 2) + (K - 1) * (K - 1)) * ((r - 2) + (K - 1) * (K - 1))) - 4 * v := by grind
  omega
