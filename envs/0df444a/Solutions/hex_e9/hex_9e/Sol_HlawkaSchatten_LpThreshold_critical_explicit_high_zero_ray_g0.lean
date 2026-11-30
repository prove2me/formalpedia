-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:24:30.933131+00:00
-- url     : https://prove2.me/submissions/01781bfb-edb4-4307-91e7-2e0ab25b12df

import Theorems.hex_5e.hex_87.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g0_rational440pack0
import Theorems.hex_c2.hex_c8.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g0_rational440pack1
import Theorems.hex_f8.hex_45.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g0_rational440pack2
import Theorems.hex_17.hex_1f.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g0_rational440pack3
import Theorems.hex_e0.hex_ac.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g0_rational440pack4
import Theorems.hex_1a.hex_c9.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g0_rational440pack5
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)], ![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hx0 : ((-1:ℚ):ℝ)≤x := by simpa only [Rat.cast_neg, Rat.cast_one] using (abs_le.mp hx).1
  have hx1 : x≤((1:ℚ):ℝ) := by simpa only [Rat.cast_one] using (abs_le.mp hx).2
  have hy0 : ((-1:ℚ):ℝ)≤y := by simpa only [Rat.cast_neg, Rat.cast_one] using (abs_le.mp hy).1
  have hy1 : y≤((1:ℚ):ℝ) := by simpa only [Rat.cast_one] using (abs_le.mp hy).2
  rcases le_total x ((0:ℚ):ℝ) with cut | cut
  · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack5 x y (Or.inr (Or.inr (⟨⟨hx0,cut⟩,⟨hy0,hy1⟩⟩)))
  · rcases le_total y ((0:ℚ):ℝ) with cut1 | cut1
    · rcases le_total x ((1/2:ℚ):ℝ) with cut10 | cut10
      · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack4 x y (Or.inl (⟨⟨cut,cut10⟩,⟨hy0,cut1⟩⟩))
      · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack3 x y (Or.inl (⟨⟨cut10,hx1⟩,⟨hy0,cut1⟩⟩))
    · rcases le_total x ((1/2:ℚ):ℝ) with cut11 | cut11
      · rcases le_total y ((1/2:ℚ):ℝ) with cut110 | cut110
        · rcases le_total x ((1/4:ℚ):ℝ) with cut1100 | cut1100
          · rcases le_total y ((1/4:ℚ):ℝ) with cut11000 | cut11000
            · rcases le_total x ((1/8:ℚ):ℝ) with cut110000 | cut110000
              · rcases le_total y ((1/8:ℚ):ℝ) with cut1100000 | cut1100000
                · rcases le_total x ((1/16:ℚ):ℝ) with cut11000000 | cut11000000
                  · rcases le_total y ((1/16:ℚ):ℝ) with cut110000000 | cut110000000
                    · rcases le_total x ((1/32:ℚ):ℝ) with cut1100000000 | cut1100000000
                      · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack2 x y (Or.inl (⟨⟨cut,cut1100000000⟩,⟨cut1,cut110000000⟩⟩))
                      · rcases le_total y ((1/32:ℚ):ℝ) with cut11000000001 | cut11000000001
                        · rcases le_total y ((1/64:ℚ):ℝ) with cut110000000010 | cut110000000010
                          · rcases le_total y ((1/128:ℚ):ℝ) with cut1100000000100 | cut1100000000100
                            · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack1 x y (Or.inr (Or.inl (⟨⟨cut1100000000,cut11000000⟩,⟨cut1,cut1100000000100⟩⟩)))
                            · rcases le_total x ((3/64:ℚ):ℝ) with cut11000000001001 | cut11000000001001
                              · rcases le_total x ((5/128:ℚ):ℝ) with cut110000000010010 | cut110000000010010
                                · rcases le_total y ((3/256:ℚ):ℝ) with cut1100000000100100 | cut1100000000100100
                                  · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack5 x y (Or.inr (Or.inl (⟨⟨cut1100000000,cut110000000010010⟩,⟨cut1100000000100,cut1100000000100100⟩⟩)))
                                  · rcases le_total x ((9/256:ℚ):ℝ) with cut11000000001001001 | cut11000000001001001
                                    · rcases le_total y ((7/512:ℚ):ℝ) with cut110000000010010010 | cut110000000010010010
                                      · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack0 x y (Or.inr (Or.inl (⟨⟨cut1100000000,cut11000000001001001⟩,⟨cut1100000000100100,cut110000000010010010⟩⟩)))
                                      · rcases le_total x ((17/512:ℚ):ℝ) with cut1100000000100100101 | cut1100000000100100101
                                        · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack3 x y (Or.inr (⟨⟨cut1100000000,cut1100000000100100101⟩,⟨cut110000000010010010,cut110000000010⟩⟩))
                                        · rcases le_total y ((15/1024:ℚ):ℝ) with cut11000000001001001011 | cut11000000001001001011
                                          · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack0 x y (Or.inl (⟨⟨cut1100000000100100101,cut11000000001001001⟩,⟨cut110000000010010010,cut11000000001001001011⟩⟩))
                                          · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack4 x y (Or.inr (⟨⟨cut1100000000100100101,cut11000000001001001⟩,⟨cut11000000001001001011,cut110000000010⟩⟩))
                                    · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack1 x y (Or.inl (⟨⟨cut11000000001001001,cut110000000010010⟩,⟨cut1100000000100100,cut110000000010⟩⟩))
                                · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack2 x y (Or.inr (Or.inl (⟨⟨cut110000000010010,cut11000000001001⟩,⟨cut1100000000100,cut110000000010⟩⟩)))
                              · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack0 x y (Or.inr (Or.inr (⟨⟨cut11000000001001,cut11000000⟩,⟨cut1100000000100,cut110000000010⟩⟩)))
                          · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack5 x y (Or.inl (⟨⟨cut1100000000,cut11000000⟩,⟨cut110000000010,cut11000000001⟩⟩))
                        · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack2 x y (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨cut1100000000,cut11000000⟩,⟨cut11000000001,cut110000000⟩⟩)))))
                    · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack2 x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨cut,cut11000000⟩,⟨cut110000000,cut1100000⟩⟩))))))
                  · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack1 x y (Or.inr (Or.inr (⟨⟨cut11000000,cut110000⟩,⟨cut1,cut1100000⟩⟩)))
                · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack2 x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨cut,cut110000⟩,⟨cut1100000,cut11000⟩⟩)))))))
              · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack2 x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨cut110000,cut1100⟩,⟨cut1,cut11000⟩⟩))))))))
            · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack2 x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨cut,cut1100⟩,⟨cut11000,cut110⟩⟩)))))))))
          · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack2 x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨cut1100,cut11⟩,⟨cut1,cut110⟩⟩))))))))))
        · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack2 x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨⟨cut,cut11⟩,⟨cut110,hy1⟩⟩))))))))))
      · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack2 x y (Or.inr (Or.inr (Or.inl (⟨⟨cut11,hx1⟩,⟨cut1,hy1⟩⟩))))

#print axioms solution
