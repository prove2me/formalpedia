-- Prove2me | solution 1 for syracuse_descent_coprime_to_six_combined_1996488704_to_2373976064
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T15:41:29.276284+00:00
-- url     : https://prove2.me/submissions/37330766-3108-4c3a-ada9-19b1ad06472e

import Theorems.hex_c6.hex_b1.Thm_syracuse_descent_coprime_to_six_1996488704_to_2009071616
import Theorems.hex_8b.hex_b6.Thm_syracuse_descent_coprime_to_six_2009071616_to_2021654528
import Theorems.hex_42.hex_21.Thm_syracuse_descent_coprime_to_six_2021654528_to_2034237440
import Theorems.hex_01.hex_29.Thm_syracuse_descent_coprime_to_six_2034237440_to_2046820352
import Theorems.hex_67.hex_ed.Thm_syracuse_descent_coprime_to_six_2046820352_to_2059403264
import Theorems.hex_9e.hex_01.Thm_syracuse_descent_coprime_to_six_2059403264_to_2071986176
import Theorems.hex_b8.hex_82.Thm_syracuse_descent_coprime_to_six_2071986176_to_2084569088
import Theorems.hex_7e.hex_11.Thm_syracuse_descent_coprime_to_six_2084569088_to_2097152000
import Theorems.hex_bc.hex_1f.Thm_syracuse_descent_coprime_to_six_2097152000_to_2109734912
import Theorems.hex_51.hex_c8.Thm_syracuse_descent_coprime_to_six_2109734912_to_2122317824
import Theorems.hex_d5.hex_96.Thm_syracuse_descent_coprime_to_six_2122317824_to_2134900736
import Theorems.hex_6f.hex_4f.Thm_syracuse_descent_coprime_to_six_2134900736_to_2147483648
import Theorems.hex_ab.hex_63.Thm_syracuse_descent_coprime_to_six_2147483648_to_2160066560
import Theorems.hex_5d.hex_24.Thm_syracuse_descent_coprime_to_six_2160066560_to_2172649472
import Theorems.hex_05.hex_29.Thm_syracuse_descent_coprime_to_six_2172649472_to_2185232384
import Theorems.hex_e5.hex_4f.Thm_syracuse_descent_coprime_to_six_2185232384_to_2197815296
import Theorems.hex_cb.hex_ea.Thm_syracuse_descent_coprime_to_six_2197815296_to_2210398208
import Theorems.hex_7b.hex_1e.Thm_syracuse_descent_coprime_to_six_2210398208_to_2222981120
import Theorems.hex_19.hex_e8.Thm_syracuse_descent_coprime_to_six_2222981120_to_2235564032
import Theorems.hex_99.hex_98.Thm_syracuse_descent_coprime_to_six_2235564032_to_2248146944
import Theorems.hex_54.hex_d0.Thm_syracuse_descent_coprime_to_six_2248146944_to_2260729856
import Theorems.hex_8b.hex_1b.Thm_syracuse_descent_coprime_to_six_2260729856_to_2273312768
import Theorems.hex_b9.hex_96.Thm_syracuse_descent_coprime_to_six_2273312768_to_2285895680
import Theorems.hex_2e.hex_2c.Thm_syracuse_descent_coprime_to_six_2285895680_to_2298478592
import Theorems.hex_f0.hex_25.Thm_syracuse_descent_coprime_to_six_2298478592_to_2311061504
import Theorems.hex_ff.hex_78.Thm_syracuse_descent_coprime_to_six_2311061504_to_2323644416
import Theorems.hex_68.hex_a5.Thm_syracuse_descent_coprime_to_six_2323644416_to_2336227328
import Theorems.hex_8d.hex_47.Thm_syracuse_descent_coprime_to_six_2336227328_to_2348810240
import Theorems.hex_28.hex_31.Thm_syracuse_descent_coprime_to_six_2348810240_to_2361393152
import Theorems.hex_a6.hex_96.Thm_syracuse_descent_coprime_to_six_2361393152_to_2373976064

/-
  Case split over the 30 adjacent proved bands of width 12*2^20 that partition
  [1996488704, 2373976064); same shape as the accepted combined-interval
  submission 1210d5bc by user Jie Luo for
  syracuse_descent_coprime_to_six_combined_826277888_to_1241513984.
-/

theorem solution (n : ℕ) (hl : 1996488704 ≤ n) (hu : n < 2373976064) (ho : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by
  by_cases hBand1 : n < 2185232384
  · by_cases hBand2 : n < 2084569088
    · by_cases hBand3 : n < 2034237440
      · by_cases hBand4 : n < 2009071616
        · exact syracuse_descent_coprime_to_six_1996488704_to_2009071616 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2021654528
          · exact syracuse_descent_coprime_to_six_2009071616_to_2021654528 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2021654528_to_2034237440 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 2059403264
        · by_cases hBand5 : n < 2046820352
          · exact syracuse_descent_coprime_to_six_2034237440_to_2046820352 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2046820352_to_2059403264 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2071986176
          · exact syracuse_descent_coprime_to_six_2059403264_to_2071986176 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2071986176_to_2084569088 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 2134900736
      · by_cases hBand4 : n < 2109734912
        · by_cases hBand5 : n < 2097152000
          · exact syracuse_descent_coprime_to_six_2084569088_to_2097152000 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2097152000_to_2109734912 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2122317824
          · exact syracuse_descent_coprime_to_six_2109734912_to_2122317824 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2122317824_to_2134900736 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 2160066560
        · by_cases hBand5 : n < 2147483648
          · exact syracuse_descent_coprime_to_six_2134900736_to_2147483648 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2147483648_to_2160066560 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2172649472
          · exact syracuse_descent_coprime_to_six_2160066560_to_2172649472 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2172649472_to_2185232384 n (by omega) (by omega) ho h3
  · by_cases hBand2 : n < 2273312768
    · by_cases hBand3 : n < 2222981120
      · by_cases hBand4 : n < 2197815296
        · exact syracuse_descent_coprime_to_six_2185232384_to_2197815296 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2210398208
          · exact syracuse_descent_coprime_to_six_2197815296_to_2210398208 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2210398208_to_2222981120 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 2248146944
        · by_cases hBand5 : n < 2235564032
          · exact syracuse_descent_coprime_to_six_2222981120_to_2235564032 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2235564032_to_2248146944 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2260729856
          · exact syracuse_descent_coprime_to_six_2248146944_to_2260729856 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2260729856_to_2273312768 n (by omega) (by omega) ho h3
    · by_cases hBand3 : n < 2323644416
      · by_cases hBand4 : n < 2298478592
        · by_cases hBand5 : n < 2285895680
          · exact syracuse_descent_coprime_to_six_2273312768_to_2285895680 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2285895680_to_2298478592 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2311061504
          · exact syracuse_descent_coprime_to_six_2298478592_to_2311061504 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2311061504_to_2323644416 n (by omega) (by omega) ho h3
      · by_cases hBand4 : n < 2348810240
        · by_cases hBand5 : n < 2336227328
          · exact syracuse_descent_coprime_to_six_2323644416_to_2336227328 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2336227328_to_2348810240 n (by omega) (by omega) ho h3
        · by_cases hBand5 : n < 2361393152
          · exact syracuse_descent_coprime_to_six_2348810240_to_2361393152 n (by omega) (by omega) ho h3
          · exact syracuse_descent_coprime_to_six_2361393152_to_2373976064 n (by omega) (by omega) ho h3
