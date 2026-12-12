-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.latin_square_weyl_high_n_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:28:00.368197+00:00
-- url     : https://prove2.me/submissions/c56c6182-a2fb-4453-982a-cca008631d22

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S
import Theorems.hex_05.hex_13.Thm_DrgCeilingBreakersTwistedGrassmann_mul_nonneg_of_nonneg
import Theorems.hex_00.hex_ac.Thm_DrgCeilingBreakersTwistedGrassmann_mul_pos_of_pos_pos

open DrgCeilingBreakersTwistedGrassmann

theorem solution (g n : Int) (hg : g ≥ 2) (hn_lo : n ≥ g + 1)
    (hn : n ≥ g * g - 3 * g + 2) :
    let k := g * (n - 1)
    let lam := (n - 2) + (g - 1) * (g - 2)
    let mu := g * (g - 1)
    let x_hi := g * g - 3 * g + 1
    2 * x_hi ≤ lam ∧
    bsmExcNum k lam mu x_hi = 2 * (g - 1) * (n - 1) * (g * g - 2 * g + 2) ∧
    bsmExcNum k lam mu x_hi > 0 := by
  dsimp only [bsmExcNum]
  have h2x : 2 * (g * g - 3 * g + 1) ≤ (n - 2) + (g - 1) * (g - 2) := by
    have : (g - 1) * (g - 2) = g * g - 3 * g + 2 := by grind
    omega
  have hid :
      4 * (g * g - 3 * g + 1) * ((g * g - 3 * g + 1) - ((n - 2) + (g - 1) * (g - 2))) +
        2 * (g * (n - 1)) * (g * (g - 1) - 2) =
      2 * (g - 1) * (n - 1) * (g * g - 2 * g + 2) := by
    grind
  have hn1 : n - 1 > 0 := by omega
  have hq : g * g - 2 * g + 2 > 0 := by
    have hsq : (g - 1) * (g - 1) ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
    have : (g - 1) * (g - 1) = g * g - 2 * g + 1 := by grind
    omega
  exact ⟨h2x, hid, by rw [hid]; exact mul_pos_of_pos_pos (mul_pos_of_pos_pos (by omega) hn1) hq⟩
