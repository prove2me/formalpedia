-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:13:56.779211+00:00
-- url     : https://prove2.me/submissions/7bef48a7-890f-472b-883f-ec0c8f823cd8

import Theorems.hex_b6.hex_ab.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g1_r0
import Theorems.hex_53.hex_69.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g1_r10
import Theorems.hex_4b.hex_e8.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g1_r110
import Theorems.hex_bc.hex_88.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g1_r1110
import Theorems.hex_a1.hex_7c.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g1_r11110
import Theorems.hex_ea.hex_28.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g1_r111110
import Theorems.hex_d8.hex_3a.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g1_r111111
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (347/800:ℚ), (9/160:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (1/20:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (9/160:ℚ), (11/800:ℚ)], ![(79/160:ℚ), (11/25:ℚ), (9/160:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (339/800:ℚ), (9/160:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (347/800:ℚ), (9/160:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (1/25:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (1/20:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(38003/500000:ℚ), (45001417/100000000:ℚ), (47397983/100000000:ℚ)], ![(17439/250000:ℚ), (45626417/100000000:ℚ), (47397983/100000000:ℚ)], ![(17439/250000:ℚ), (45001417/100000000:ℚ), (48022983/100000000:ℚ)], ![(26439/400000:ℚ), (71626417/160000000:ℚ), (77797983/160000000:ℚ)], ![(61/800:ℚ), (71/160:ℚ), (12/25:ℚ)], ![(53/800:ℚ), (71/160:ℚ), (49/100:ℚ)], ![(3/50:ℚ), (23/50:ℚ), (12/25:ℚ)], ![(3/50:ℚ), (9/20:ℚ), (49/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hxLo : ((-1:ℚ):ℝ)≤x := by simpa using (abs_le.mp hx).1
  have hxHi : x≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hx).2
  have hyLo : ((-1:ℚ):ℝ)≤y := by simpa using (abs_le.mp hy).1
  have hyHi : y≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hy).2
  rcases le_total y ((0:ℚ):ℝ) with half | half
  · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g1_r0 x y ⟨hxLo,hxHi⟩ ⟨hyLo,half⟩
  · rcases le_total x ((0:ℚ):ℝ) with half1 | half1
    · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g1_r10 x y ⟨hxLo,half1⟩ ⟨half,hyHi⟩
    · rcases le_total y ((1/2:ℚ):ℝ) with half11 | half11
      · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g1_r110 x y ⟨half1,hxHi⟩ ⟨half,half11⟩
      · rcases le_total x ((1/2:ℚ):ℝ) with half111 | half111
        · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g1_r1110 x y ⟨half1,half111⟩ ⟨half11,hyHi⟩
        · rcases le_total y ((3/4:ℚ):ℝ) with half1111 | half1111
          · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g1_r11110 x y ⟨half111,hxHi⟩ ⟨half11,half1111⟩
          · rcases le_total x ((3/4:ℚ):ℝ) with half11111 | half11111
            · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g1_r111110 x y ⟨half111,half11111⟩ ⟨half1111,hyHi⟩
            · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g1_r111111 x y ⟨half11111,hxHi⟩ ⟨half1111,hyHi⟩

#print axioms solution
