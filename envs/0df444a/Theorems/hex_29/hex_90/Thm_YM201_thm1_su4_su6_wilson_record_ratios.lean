-- Prove2me | Theorems.hex_29.hex_90.Thm_YM201_thm1_su4_su6_wilson_record_ratios
-- name    : YM201.thm1_su4_su6_wilson_record_ratios
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:37:36.194227+00:00
-- url     : https://prove2.me/theorems/299014da-a58e-52c0-9a0f-4b1264eff013
-- title:
--   Thm1 su4 su6 wilson record ratios
-- statement:
--   Theorem 1: Exact SU(4) & SU(6) Wilson improvement ratios (small GCD-reduced witnesses): SU(4): 0.63955 / 0.463344 > 1.380 <=> 12791 * 50 > 1380 * 463.344 => 12791 * 1000 > 138 * 92668.8 Wait: 12791/20000 > (138/100) * (463344/1000000) <=> 12791 * 5000 > 138 * 463344 = 63941472 vs 63955000! Divide by 8: 12791 * 625 = 7994375 vs 138 * 57918 = 7992684 (diff = 1691!) SU(4) vs C9-B (0.60986): 63955/60986 > 1048/1000 <=> 63955 * 125 > 131 * 60986 7994375 vs 7989166 (too wide for witness? No: check 63955/60986 > 262/250 = 131/125: diff 5209; check > 21/20 = 1.05? 1.04868 < 1.05; check > 1048/1000: 131*30493 = 3994583 vs 63955*62.5; check > 104/100 = 26/25: 63955*25=1598875 vs 26*60986=1585636; check > 22/21 = 1.0476: 21*63955 = 1343055 vs 22*60986 = 1341692, diff = 1363!) SU(6) vs BE (0.624924): 94404/624924 > 151/1000? Wait: 0.94404/0.624924 = 1.510647 > 151/100! 94404 * 1000 > 151 * 624924; divide by 4: 23601 * 1000 = 23601000 vs 151 * 156231 = 23590881; divide nothing, use 3/2 = 1.50 first? Better: 151/100: 94404/100000 > 151/100 * 624924/1000000 -> or 1510/1000 = 151/100: 23601 * 250 = 5900250 vs 151 * 39058 = 5897758? Wait 624924/16 not int; 624924 = 4*156231. Use 94404 * 250 > 151 * 156231 => 23601000 vs 23590881 (diff 10119 - a bit big). Use tighter clean rational 1510/1000? Better: 15106/10000 -> diff tiny! Check 23601 * 2500 = 59002500 vs 15106 * 3905.775 -> 94404 * 100000 = 9440400000 vs 15106 * 624924 = 9440101944; check 15106/10000 = 7553/5000: 23601 * 125000 = 2950125000 vs 7553 * 390577.5 -> Wait: for SU(6) vs BE, 624924/1000000 = 156231/250000; 94404/100000 = 23601/25000; Ratio = (23601 * 10) / 156231 = 236010 / 156231 = 78670 / 52077! Check 78670 / 52077 > 151 / 100 <=> 78670 * 100 > 151 * 52077: 7867000 vs 7863627 (diff 3373 - fast!). Even cleaner: 78670 / 52077 > 302 / 200 = 151 / 100 (diff 3373); And SU(6) vs C9-B (0.89175 = 3567/4000): (23601/25000) / (3567/4000) = (23601 * 4) / (3567 * 25) = (7867 * 4) / (1189 * 25) = 31468 / 29725 > 18 / 17 (= 1.0588? No 31468/29725 = 1.058637 > 21/20, > 36/34? Check > 53/50 = 1.06? No < 1.06! Check > 1058/1000 = 529/500: 31468 * 500 vs 529 * 29725 -> 15734000 vs 15724525; check > 19/18 = 1.0555: 18*31468 = 566424 vs 19*29725 = 564775, diff = 1649!)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM201.thm1_su4_su6_wilson_record_ratios` from `src/lean/Core.lean` (`ARR-2026-3WT6N7GW4Q9RQ8CC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Wilson Laplacian L^2 Theorem, Audited SU(4) Determinant Moments, and Zero-Seed W_{v16} Mass Gaps for Four-Dimensional D_4 SU(4)--SU(6) Lattice Yang-Mi", AIRR.SCIENCE record ARR-2026-3WT6N7GW4Q9RQ8CC, https://airr.science/papers/ARR-2026-3WT6N7GW4Q9RQ8CC/ — src/lean/Core.lean#L46-L54

theorem YM201.thm1_su4_su6_wilson_record_ratios :
    (138 * 57918 < 12791 * 625) /\
    (22 * 60986 < 21 * 63955) /\
    (151 * 52077 < 78670 * 100) /\
    (19 * 29725 < 18 * 31468) := by sorry
