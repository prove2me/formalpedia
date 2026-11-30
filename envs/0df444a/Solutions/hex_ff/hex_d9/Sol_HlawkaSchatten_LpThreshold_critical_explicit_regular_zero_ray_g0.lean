-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T20:05:23.63015+00:00
-- url     : https://prove2.me/submissions/d7b8b2ae-f200-4611-99bb-bf8a6111a283

import Theorems.hex_5d.hex_e6.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g0_packKeep75_0
import Theorems.hex_93.hex_fd.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g0_packKeep75_1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(31/240:ℚ), (209/480:ℚ), (209/480:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (6897/16000:ℚ), (6897/16000:ℚ), (1/100:ℚ)], ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ), (0:ℚ)], ![(99/1000:ℚ), (891/2000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(31/240:ℚ), (499/1200:ℚ), (91/200:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (16467/40000:ℚ), (9009/20000:ℚ), (1/100:ℚ)], ![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)], ![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(1/10:ℚ), (43/100:ℚ), (47/100:ℚ), (0:ℚ)], ![(99/1000:ℚ), (4257/10000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(209/480:ℚ), (209/480:ℚ), (31/240:ℚ)], ![(1802234943/4194304000:ℚ), (454174677/1048576000:ℚ), (575370349/4194304000:ℚ)], ![(9/20:ℚ), (9/20:ℚ), (1/10:ℚ)], ![(232685229/524288000:ℚ), (3756390879/8388608000:ℚ), (909253457/8388608000:ℚ)], ![(91/200:ℚ), (499/1200:ℚ), (31/240:ℚ)], ![(18780999393/41943040000:ℚ), (2175908999/5242880000:ℚ), (1150953723/8388608000:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)], ![(9705881931/20971520000:ℚ), (4349371773/10485760000:ℚ), (2566894523/20971520000:ℚ)], ![(47/100:ℚ), (43/100:ℚ), (1/10:ℚ)], ![(2427809839/5242880000:ℚ), (17972295103/41943040000:ℚ), (909653237/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hx0 : ((-1:ℚ):ℝ)≤x := by simpa only [Rat.cast_neg, Rat.cast_one] using (abs_le.mp hx).1
  have hx1 : x≤((1:ℚ):ℝ) := by simpa only [Rat.cast_one] using (abs_le.mp hx).2
  have hy0 : ((-1:ℚ):ℝ)≤y := by simpa only [Rat.cast_neg, Rat.cast_one] using (abs_le.mp hy).1
  have hy1 : y≤((1:ℚ):ℝ) := by simpa only [Rat.cast_one] using (abs_le.mp hy).2
  rcases le_total y ((0:ℚ):ℝ) with cut | cut
  · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g0_packKeep75_1 x y (Or.inl (⟨⟨hx0,hx1⟩,⟨hy0,cut⟩⟩))
  · rcases le_total x ((0:ℚ):ℝ) with cut1 | cut1
    · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g0_packKeep75_1 x y (Or.inr (⟨⟨hx0,cut1⟩,⟨cut,hy1⟩⟩))
    · rcases le_total y ((1/2:ℚ):ℝ) with cut11 | cut11
      · rcases le_total x ((1/2:ℚ):ℝ) with cut110 | cut110
        · rcases le_total y ((1/4:ℚ):ℝ) with cut1100 | cut1100
          · rcases le_total x ((1/4:ℚ):ℝ) with cut11000 | cut11000
            · rcases le_total x ((1/8:ℚ):ℝ) with cut110000 | cut110000
              · rcases le_total y ((1/8:ℚ):ℝ) with cut1100000 | cut1100000
                · rcases le_total x ((1/16:ℚ):ℝ) with cut11000000 | cut11000000
                  · rcases le_total y ((1/16:ℚ):ℝ) with cut110000000 | cut110000000
                    · rcases le_total x ((1/32:ℚ):ℝ) with cut1100000000 | cut1100000000
                      · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g0_packKeep75_0 x y (Or.inl (⟨⟨cut1,cut1100000000⟩,⟨cut,cut110000000⟩⟩))
                      · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g0_packKeep75_0 x y (Or.inr (Or.inl (⟨⟨cut1100000000,cut11000000⟩,⟨cut,cut110000000⟩⟩)))
                    · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g0_packKeep75_0 x y (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨cut1,cut11000000⟩,⟨cut110000000,cut1100000⟩⟩)))))
                  · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g0_packKeep75_0 x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨cut11000000,cut110000⟩,⟨cut,cut1100000⟩⟩))))))
                · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g0_packKeep75_0 x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨cut1,cut110000⟩,⟨cut1100000,cut1100⟩⟩)))))))
              · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g0_packKeep75_0 x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨cut110000,cut11000⟩,⟨cut,cut1100⟩⟩))))))))
            · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g0_packKeep75_0 x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨cut11000,cut110⟩,⟨cut,cut1100⟩⟩)))))))))
          · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g0_packKeep75_0 x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨cut1,cut110⟩,⟨cut1100,cut11⟩⟩))))))))))
        · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g0_packKeep75_0 x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨⟨cut110,hx1⟩,⟨cut,cut11⟩⟩))))))))))
      · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g0_packKeep75_0 x y (Or.inr (Or.inr (Or.inl (⟨⟨cut1,hx1⟩,⟨cut11,hy1⟩⟩))))

#print axioms solution
