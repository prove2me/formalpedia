-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T20:05:31.285159+00:00
-- url     : https://prove2.me/submissions/29d55053-20b1-4198-956c-1fe2161b9b6d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_70.hex_5a.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g4_packKeep75_0
import Theorems.hex_7d.hex_e8.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g4_packKeep75_1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ), (0:ℚ)], ![(33/100:ℚ), (33/100:ℚ), (33/100:ℚ), (1/100:ℚ)], ![(11/40:ℚ), (29/80:ℚ), (29/80:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (2871/8000:ℚ), (2871/8000:ℚ), (1/100:ℚ)], ![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)], ![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(11/40:ℚ), (97/300:ℚ), (241/600:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (3201/10000:ℚ), (7953/20000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ)], ![(556501661/1677721600:ℚ), (17485341/52428800:ℚ), (561689027/1677721600:ℚ)], ![(29/80:ℚ), (29/80:ℚ), (11/40:ℚ)], ![(3021715571/8388608000:ℚ), (3041210821/8388608000:ℚ), (290710201/1048576000:ℚ)], ![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)], ![(16729161281/41943040000:ℚ), (1573493409/5242880000:ℚ), (12625931447/41943040000:ℚ)], ![(241/600:ℚ), (97/300:ℚ), (11/40:ℚ)], ![(16734985131/41943040000:ℚ), (6789563877/20971520000:ℚ), (2325785423/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hx0 : ((-1:ℚ):ℝ)≤x := by simpa only [Rat.cast_neg, Rat.cast_one] using (abs_le.mp hx).1
  have hx1 : x≤((1:ℚ):ℝ) := by simpa only [Rat.cast_one] using (abs_le.mp hx).2
  have hy0 : ((-1:ℚ):ℝ)≤y := by simpa only [Rat.cast_neg, Rat.cast_one] using (abs_le.mp hy).1
  have hy1 : y≤((1:ℚ):ℝ) := by simpa only [Rat.cast_one] using (abs_le.mp hy).2
  rcases le_total x ((0:ℚ):ℝ) with cut | cut
  · rcases le_total y ((0:ℚ):ℝ) with cut0 | cut0
    · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g4_packKeep75_1 x y (Or.inr (Or.inl (⟨⟨hx0,cut⟩,⟨hy0,cut0⟩⟩)))
    · rcases le_total x ((-1/2:ℚ):ℝ) with cut01 | cut01
      · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g4_packKeep75_1 x y (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨hx0,cut01⟩,⟨cut0,hy1⟩⟩)))))
      · rcases le_total y ((1/2:ℚ):ℝ) with cut011 | cut011
        · rcases le_total x ((-1/4:ℚ):ℝ) with cut0110 | cut0110
          · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g4_packKeep75_0 x y (⟨⟨cut01,cut0110⟩,⟨cut0,cut011⟩⟩)
          · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g4_packKeep75_1 x y (Or.inl (⟨⟨cut0110,cut⟩,⟨cut0,cut011⟩⟩))
        · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g4_packKeep75_1 x y (Or.inr (Or.inr (Or.inr (Or.inr (⟨⟨cut01,cut⟩,⟨cut011,hy1⟩⟩)))))
  · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g4_packKeep75_1 x y (Or.inr (Or.inr (Or.inl (⟨⟨cut,hx1⟩,⟨hy0,hy1⟩⟩))))

#print axioms solution
