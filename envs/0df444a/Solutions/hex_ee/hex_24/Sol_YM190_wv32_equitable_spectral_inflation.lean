-- Prove2me | solution 1 for YM190.wv32_equitable_spectral_inflation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:55:03.010712+00:00
-- url     : https://prove2.me/submissions/6eedc45e-b65c-4cba-a28e-d25264b28303

import Theorems.hex_84.hex_25.Thm_YM190_add_assoc_c
import Theorems.hex_79.hex_b5.Thm_YM190_add_le_add_c
import Theorems.hex_ca.hex_4e.Thm_YM190_add_le_add_left_c
import Theorems.hex_fe.hex_41.Thm_YM190_add_mul_c
import Theorems.hex_54.hex_8a.Thm_YM190_add_triples
import Theorems.hex_8e.hex_a4.Thm_YM190_mul_le_mul_right_c
import Theorems.hex_88.hex_ec.Thm_YM190_mul_pos_c
import Theorems.hex_a2.hex_0a.Thm_YM190_mul_prod_expand
import Theorems.hex_a5.hex_b5.Thm_YM190_mul_sq_expand

open YM190

theorem solution (cs cd : Nat) (hcd : 1 ≤ cd) :
    (4 + 1 = 5) ∧ (29 + 12 = 41) ∧ (1 + 3 = 4) ∧ (12 + 16 = 28) ∧
    ((1 * cs + 13 * cd) * (1 * cs + 13 * cd) + (2 * cs + 24 * cd) * (2 * cs + 24 * cd) =
      5 * (cs * cs) + 122 * (cs * cd) + 745 * (cd * cd)) ∧
    ((1 * cs + 11 * cd) * (1 * cs + 11 * cd) + (2 * cs + 26 * cd) * (2 * cs + 24 * cd) =
      5 * (cs * cs) + 122 * (cs * cd) + 745 * (cd * cd)) ∧
    ((2 * cs + 27 * cd) * (2 * cs + 27 * cd) + 1 ≤
      5 * (cs * cs) + 122 * (cs * cd) + 745 * (cd * cd)) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [mul_sq_expand 1 13 cs cd, mul_sq_expand 2 24 cs cd, add_triples]
  · rw [mul_sq_expand 1 11 cs cd, mul_prod_expand 2 26 2 24 cs cd, add_triples]
  · rw [mul_sq_expand 2 27 cs cd]
    have h45 : 4 * (cs * cs) ≤ 5 * (cs * cs) := mul_le_mul_right_c (cs * cs) (by decide)
    have h108 : 108 * (cs * cd) ≤ 122 * (cs * cd) := mul_le_mul_right_c (cs * cd) (by decide)
    have hcd2 : 1 ≤ cd * cd := mul_pos_c hcd hcd
    have h16 : 1 ≤ 16 * (cd * cd) := mul_pos_c (by decide) hcd2
    have h729 : 729 * (cd * cd) + 1 ≤ 745 * (cd * cd) := by
      have hdiff : 729 * (cd * cd) + 16 * (cd * cd) = 745 * (cd * cd) := by rw [← add_mul_c]
      rw [← hdiff]
      exact add_le_add_left_c h16 (729 * (cd * cd))
    rw [add_assoc_c]
    exact add_le_add_c (add_le_add_c h45 h108) h729
