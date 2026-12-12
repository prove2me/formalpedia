-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm41_master_cycle8_summary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:49:19.169324+00:00
-- url     : https://prove2.me/submissions/301107cd-c355-4688-98b6-00c8dd566d38

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC
import Theorems.hex_b3.hex_23.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm01_31_100_shatters_c7_deg9
import Theorems.hex_69.hex_73.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm08_strict_milestone_chain
import Theorems.hex_90.hex_98.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm09_s7_rc_ge_4_exact_third_identity
import Theorems.hex_a9.hex_de.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm13_rchain_r_ge_4_exact_third
import Theorems.hex_78.hex_82.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm15_s1_book_exact_third

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution :
    dC7Deg9Hi < d31 ∧
    d31 < d32 ∧
    d32 < dThird ∧
    (∀ q : Int, 0 ≤ q → 3 * q ≤ 1 → 0 ≤ q * (5 - 3 * q)) ∧
    (∀ r : Int, 4 ≤ r → 4 * (2 * r + 1) ≤ 9 * r) ∧
    (∀ (S x y z v1 w1 qbc t d : Int),
      x + y + z = S → v1 + qbc ≤ y → w1 + qbc = z → t ≤ qbc →
      y + qbc ≤ d → x - v1 + w1 - 2 * t ≤ d → S ≤ 3 * d) :=
  ⟨thm01_31_100_shatters_c7_deg9,
   thm08_strict_milestone_chain.2.2.2.2.2.2.1,
   thm08_strict_milestone_chain.2.2.2.2.2.2.2,
   thm09_s7_rc_ge_4_exact_third_identity,
   thm13_rchain_r_ge_4_exact_third,
   thm15_s1_book_exact_third⟩
