-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_arith_exp6_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:57:54.286469+00:00
-- url     : https://prove2.me/submissions/bcd4a323-4913-4df2-99c8-e123a1052a33

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_71.hex_d4.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag
import Theorems.hex_59.hex_fb.Thm_PriorAgnosticAgg_exp6_tail_sq_le

universe u

namespace PriorAgnosticAgg

namespace ExpSand

set_option maxHeartbeats 4000000 in
lemma E1Z_box0 (Z w : ℝ) (h1 : (-1/2:ℝ) ≤ Z) (h2 : Z ≤ (0:ℝ)) (h3 : (0:ℝ) ≤ w) (h4 : w ≤ (4/25:ℝ)) :
    0 ≤ 4*Z^4 - 6*Z^3*w + 4*Z^3 + 27*Z^2*w^2/8 + 3*Z^2*w/2 + 2*Z^2 - 999*Z*w^3/160 - 9*Z*w^2/16 - 729*w^6/100 + 243*w^5/40 - 16443*w^4/5120 - 783*w^3/640 + 17*w^2/32 := by
  have key : ∀ X Y U V : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ U → 0 ≤ V →
      0 ≤ 6103515625 * Y ^ (4:ℕ) * V ^ (6:ℕ) + 41015625000 * Y ^ (4:ℕ) * U * V ^ (5:ℕ) + 114560546875 * Y ^ (4:ℕ) * U ^ (2:ℕ) * V ^ (4:ℕ) + 170346093750 * Y ^ (4:ℕ) * U ^ (3:ℕ) * V ^ (3:ℕ) + 142227131250 * Y ^ (4:ℕ) * U ^ (4:ℕ) * V ^ (2:ℕ) + 63216689500 * Y ^ (4:ℕ) * U ^ (5:ℕ) * V + 11684228516 * Y ^ (4:ℕ) * U ^ (6:ℕ) + 12207031250 * X * Y ^ (3:ℕ) * V ^ (6:ℕ) + 79101562500 * X * Y ^ (3:ℕ) * U * V ^ (5:ℕ) + 215312500000 * X * Y ^ (3:ℕ) * U ^ (2:ℕ) * V ^ (4:ℕ) + 314822187500 * X * Y ^ (3:ℕ) * U ^ (3:ℕ) * V ^ (3:ℕ) + 260296181250 * X * Y ^ (3:ℕ) * U ^ (4:ℕ) * V ^ (2:ℕ) + 115172383000 * X * Y ^ (3:ℕ) * U ^ (5:ℕ) * V + 21268476564 * X * Y ^ (3:ℕ) * U ^ (6:ℕ) + 12207031250 * X ^ (2:ℕ) * Y ^ (2:ℕ) * V ^ (6:ℕ) + 74707031250 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U * V ^ (5:ℕ) + 193476562500 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (2:ℕ) * V ^ (4:ℕ) + 271179062500 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (3:ℕ) * V ^ (3:ℕ) + 216334350000 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (4:ℕ) * V ^ (2:ℕ) + 92838105750 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (5:ℕ) * V + 16688339846 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (6:ℕ) + 1503906250 * X ^ (3:ℕ) * Y * U ^ (2:ℕ) * V ^ (4:ℕ) + 5838437500 * X ^ (3:ℕ) * Y * U ^ (3:ℕ) * V ^ (3:ℕ) + 8286337500 * X ^ (3:ℕ) * Y * U ^ (4:ℕ) * V ^ (2:ℕ) + 5135195500 * X ^ (3:ℕ) * Y * U ^ (5:ℕ) * V + 1171445314 * X ^ (3:ℕ) * Y * U ^ (6:ℕ) + 332031250 * X ^ (4:ℕ) * U ^ (2:ℕ) * V ^ (4:ℕ) + 1205781250 * X ^ (4:ℕ) * U ^ (3:ℕ) * V ^ (3:ℕ) + 1573771875 * X ^ (4:ℕ) * U ^ (4:ℕ) * V ^ (2:ℕ) + 873877000 * X ^ (4:ℕ) * U ^ (5:ℕ) * V + 170869141 * X ^ (4:ℕ) * U ^ (6:ℕ) := by
    intro X Y U V hX hY hU hV; positivity
  have hk := key _ _ _ _ (by linarith : (0:ℝ) ≤ (Z - (-1/2:ℝ))) (by linarith : (0:ℝ) ≤ ((0:ℝ) - Z))
    (by linarith : (0:ℝ) ≤ (w - (0:ℝ))) (by linarith : (0:ℝ) ≤ ((4/25:ℝ) - w))
  have e : (25600:ℝ) * (4*Z^4 - 6*Z^3*w + 4*Z^3 + 27*Z^2*w^2/8 + 3*Z^2*w/2 + 2*Z^2 - 999*Z*w^3/160 - 9*Z*w^2/16 - 729*w^6/100 + 243*w^5/40 - 16443*w^4/5120 - 783*w^3/640 + 17*w^2/32) = 6103515625 * ((0:ℝ) - Z) ^ (4:ℕ) * ((4/25:ℝ) - w) ^ (6:ℕ) + 41015625000 * ((0:ℝ) - Z) ^ (4:ℕ) * (w - (0:ℝ)) * ((4/25:ℝ) - w) ^ (5:ℕ) + 114560546875 * ((0:ℝ) - Z) ^ (4:ℕ) * (w - (0:ℝ)) ^ (2:ℕ) * ((4/25:ℝ) - w) ^ (4:ℕ) + 170346093750 * ((0:ℝ) - Z) ^ (4:ℕ) * (w - (0:ℝ)) ^ (3:ℕ) * ((4/25:ℝ) - w) ^ (3:ℕ) + 142227131250 * ((0:ℝ) - Z) ^ (4:ℕ) * (w - (0:ℝ)) ^ (4:ℕ) * ((4/25:ℝ) - w) ^ (2:ℕ) + 63216689500 * ((0:ℝ) - Z) ^ (4:ℕ) * (w - (0:ℝ)) ^ (5:ℕ) * ((4/25:ℝ) - w) + 11684228516 * ((0:ℝ) - Z) ^ (4:ℕ) * (w - (0:ℝ)) ^ (6:ℕ) + 12207031250 * (Z - (-1/2:ℝ)) * ((0:ℝ) - Z) ^ (3:ℕ) * ((4/25:ℝ) - w) ^ (6:ℕ) + 79101562500 * (Z - (-1/2:ℝ)) * ((0:ℝ) - Z) ^ (3:ℕ) * (w - (0:ℝ)) * ((4/25:ℝ) - w) ^ (5:ℕ) + 215312500000 * (Z - (-1/2:ℝ)) * ((0:ℝ) - Z) ^ (3:ℕ) * (w - (0:ℝ)) ^ (2:ℕ) * ((4/25:ℝ) - w) ^ (4:ℕ) + 314822187500 * (Z - (-1/2:ℝ)) * ((0:ℝ) - Z) ^ (3:ℕ) * (w - (0:ℝ)) ^ (3:ℕ) * ((4/25:ℝ) - w) ^ (3:ℕ) + 260296181250 * (Z - (-1/2:ℝ)) * ((0:ℝ) - Z) ^ (3:ℕ) * (w - (0:ℝ)) ^ (4:ℕ) * ((4/25:ℝ) - w) ^ (2:ℕ) + 115172383000 * (Z - (-1/2:ℝ)) * ((0:ℝ) - Z) ^ (3:ℕ) * (w - (0:ℝ)) ^ (5:ℕ) * ((4/25:ℝ) - w) + 21268476564 * (Z - (-1/2:ℝ)) * ((0:ℝ) - Z) ^ (3:ℕ) * (w - (0:ℝ)) ^ (6:ℕ) + 12207031250 * (Z - (-1/2:ℝ)) ^ (2:ℕ) * ((0:ℝ) - Z) ^ (2:ℕ) * ((4/25:ℝ) - w) ^ (6:ℕ) + 74707031250 * (Z - (-1/2:ℝ)) ^ (2:ℕ) * ((0:ℝ) - Z) ^ (2:ℕ) * (w - (0:ℝ)) * ((4/25:ℝ) - w) ^ (5:ℕ) + 193476562500 * (Z - (-1/2:ℝ)) ^ (2:ℕ) * ((0:ℝ) - Z) ^ (2:ℕ) * (w - (0:ℝ)) ^ (2:ℕ) * ((4/25:ℝ) - w) ^ (4:ℕ) + 271179062500 * (Z - (-1/2:ℝ)) ^ (2:ℕ) * ((0:ℝ) - Z) ^ (2:ℕ) * (w - (0:ℝ)) ^ (3:ℕ) * ((4/25:ℝ) - w) ^ (3:ℕ) + 216334350000 * (Z - (-1/2:ℝ)) ^ (2:ℕ) * ((0:ℝ) - Z) ^ (2:ℕ) * (w - (0:ℝ)) ^ (4:ℕ) * ((4/25:ℝ) - w) ^ (2:ℕ) + 92838105750 * (Z - (-1/2:ℝ)) ^ (2:ℕ) * ((0:ℝ) - Z) ^ (2:ℕ) * (w - (0:ℝ)) ^ (5:ℕ) * ((4/25:ℝ) - w) + 16688339846 * (Z - (-1/2:ℝ)) ^ (2:ℕ) * ((0:ℝ) - Z) ^ (2:ℕ) * (w - (0:ℝ)) ^ (6:ℕ) + 1503906250 * (Z - (-1/2:ℝ)) ^ (3:ℕ) * ((0:ℝ) - Z) * (w - (0:ℝ)) ^ (2:ℕ) * ((4/25:ℝ) - w) ^ (4:ℕ) + 5838437500 * (Z - (-1/2:ℝ)) ^ (3:ℕ) * ((0:ℝ) - Z) * (w - (0:ℝ)) ^ (3:ℕ) * ((4/25:ℝ) - w) ^ (3:ℕ) + 8286337500 * (Z - (-1/2:ℝ)) ^ (3:ℕ) * ((0:ℝ) - Z) * (w - (0:ℝ)) ^ (4:ℕ) * ((4/25:ℝ) - w) ^ (2:ℕ) + 5135195500 * (Z - (-1/2:ℝ)) ^ (3:ℕ) * ((0:ℝ) - Z) * (w - (0:ℝ)) ^ (5:ℕ) * ((4/25:ℝ) - w) + 1171445314 * (Z - (-1/2:ℝ)) ^ (3:ℕ) * ((0:ℝ) - Z) * (w - (0:ℝ)) ^ (6:ℕ) + 332031250 * (Z - (-1/2:ℝ)) ^ (4:ℕ) * (w - (0:ℝ)) ^ (2:ℕ) * ((4/25:ℝ) - w) ^ (4:ℕ) + 1205781250 * (Z - (-1/2:ℝ)) ^ (4:ℕ) * (w - (0:ℝ)) ^ (3:ℕ) * ((4/25:ℝ) - w) ^ (3:ℕ) + 1573771875 * (Z - (-1/2:ℝ)) ^ (4:ℕ) * (w - (0:ℝ)) ^ (4:ℕ) * ((4/25:ℝ) - w) ^ (2:ℕ) + 873877000 * (Z - (-1/2:ℝ)) ^ (4:ℕ) * (w - (0:ℝ)) ^ (5:ℕ) * ((4/25:ℝ) - w) + 170869141 * (Z - (-1/2:ℝ)) ^ (4:ℕ) * (w - (0:ℝ)) ^ (6:ℕ) := by ring
  rw [← e] at hk
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 25600)).1 hk

set_option maxHeartbeats 4000000 in
lemma E1Z_box1 (Z w : ℝ) (h1 : (0:ℝ) ≤ Z) (h2 : Z ≤ (14/25:ℝ)) (h3 : (0:ℝ) ≤ w) (h4 : w ≤ (4/25:ℝ)) :
    0 ≤ 4*Z^4 - 6*Z^3*w + 4*Z^3 + 27*Z^2*w^2/8 + 3*Z^2*w/2 + 2*Z^2 - 999*Z*w^3/160 - 9*Z*w^2/16 - 729*w^6/100 + 243*w^5/40 - 16443*w^4/5120 - 783*w^3/640 + 17*w^2/32 := by
  have key : ∀ X Y U V : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ U → 0 ≤ V →
      0 ≤ 5187988281250 * Y ^ (4:ℕ) * U ^ (2:ℕ) * V ^ (4:ℕ) + 18840332031250 * Y ^ (4:ℕ) * U ^ (3:ℕ) * V ^ (3:ℕ) + 24590185546875 * Y ^ (4:ℕ) * U ^ (4:ℕ) * V ^ (2:ℕ) + 13654328125000 * Y ^ (4:ℕ) * U ^ (5:ℕ) * V + 2669830328125 * Y ^ (4:ℕ) * U ^ (6:ℕ) + 17675781250000 * X * Y ^ (3:ℕ) * U ^ (2:ℕ) * V ^ (4:ℕ) + 57593359375000 * X * Y ^ (3:ℕ) * U ^ (3:ℕ) * V ^ (3:ℕ) + 63513867187500 * X * Y ^ (3:ℕ) * U ^ (4:ℕ) * V ^ (2:ℕ) + 25922781250000 * X * Y ^ (3:ℕ) * U ^ (5:ℕ) * V + 2139868187500 * X * Y ^ (3:ℕ) * U ^ (6:ℕ) + 239257812500000 * X ^ (2:ℕ) * Y ^ (2:ℕ) * V ^ (6:ℕ) + 1464257812500000 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U * V ^ (5:ℕ) + 3764657226562500 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (2:ℕ) * V ^ (4:ℕ) + 5173347460937500 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (3:ℕ) * V ^ (3:ℕ) + 3980992675781250 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (4:ℕ) * V ^ (2:ℕ) + 1616287687500000 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (5:ℕ) * V + 268705310093750 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (6:ℕ) + 746484375000000 * X ^ (3:ℕ) * Y * V ^ (6:ℕ) + 4472015625000000 * X ^ (3:ℕ) * Y * U * V ^ (5:ℕ) + 11195007812500000 * X ^ (3:ℕ) * Y * U ^ (2:ℕ) * V ^ (4:ℕ) + 14965526171875000 * X ^ (3:ℕ) * Y * U ^ (3:ℕ) * V ^ (3:ℕ) + 11246210742187500 * X ^ (3:ℕ) * Y * U ^ (4:ℕ) * V ^ (2:ℕ) + 4495674343750000 * X ^ (3:ℕ) * Y * U ^ (5:ℕ) * V + 745326586937500 * X ^ (3:ℕ) * Y * U ^ (6:ℕ) + 657289062500000 * X ^ (4:ℕ) * V ^ (6:ℕ) + 3908132812500000 * X ^ (4:ℕ) * U * V ^ (5:ℕ) + 9693775878906250 * X ^ (4:ℕ) * U ^ (2:ℕ) * V ^ (4:ℕ) + 12832181738281250 * X ^ (4:ℕ) * U ^ (3:ℕ) * V ^ (3:ℕ) + 9555079248046875 * X ^ (4:ℕ) * U ^ (4:ℕ) * V ^ (2:ℕ) + 3792030109375000 * X ^ (4:ℕ) * U ^ (5:ℕ) * V + 626153814703125 * X ^ (4:ℕ) * U ^ (6:ℕ) := by
    intro X Y U V hX hY hU hV; positivity
  have hk := key _ _ _ _ (by linarith : (0:ℝ) ≤ (Z - (0:ℝ))) (by linarith : (0:ℝ) ≤ ((14/25:ℝ) - Z))
    (by linarith : (0:ℝ) ≤ (w - (0:ℝ))) (by linarith : (0:ℝ) ≤ ((4/25:ℝ) - w))
  have e : (629407744:ℝ) * (4*Z^4 - 6*Z^3*w + 4*Z^3 + 27*Z^2*w^2/8 + 3*Z^2*w/2 + 2*Z^2 - 999*Z*w^3/160 - 9*Z*w^2/16 - 729*w^6/100 + 243*w^5/40 - 16443*w^4/5120 - 783*w^3/640 + 17*w^2/32) = 5187988281250 * ((14/25:ℝ) - Z) ^ (4:ℕ) * (w - (0:ℝ)) ^ (2:ℕ) * ((4/25:ℝ) - w) ^ (4:ℕ) + 18840332031250 * ((14/25:ℝ) - Z) ^ (4:ℕ) * (w - (0:ℝ)) ^ (3:ℕ) * ((4/25:ℝ) - w) ^ (3:ℕ) + 24590185546875 * ((14/25:ℝ) - Z) ^ (4:ℕ) * (w - (0:ℝ)) ^ (4:ℕ) * ((4/25:ℝ) - w) ^ (2:ℕ) + 13654328125000 * ((14/25:ℝ) - Z) ^ (4:ℕ) * (w - (0:ℝ)) ^ (5:ℕ) * ((4/25:ℝ) - w) + 2669830328125 * ((14/25:ℝ) - Z) ^ (4:ℕ) * (w - (0:ℝ)) ^ (6:ℕ) + 17675781250000 * (Z - (0:ℝ)) * ((14/25:ℝ) - Z) ^ (3:ℕ) * (w - (0:ℝ)) ^ (2:ℕ) * ((4/25:ℝ) - w) ^ (4:ℕ) + 57593359375000 * (Z - (0:ℝ)) * ((14/25:ℝ) - Z) ^ (3:ℕ) * (w - (0:ℝ)) ^ (3:ℕ) * ((4/25:ℝ) - w) ^ (3:ℕ) + 63513867187500 * (Z - (0:ℝ)) * ((14/25:ℝ) - Z) ^ (3:ℕ) * (w - (0:ℝ)) ^ (4:ℕ) * ((4/25:ℝ) - w) ^ (2:ℕ) + 25922781250000 * (Z - (0:ℝ)) * ((14/25:ℝ) - Z) ^ (3:ℕ) * (w - (0:ℝ)) ^ (5:ℕ) * ((4/25:ℝ) - w) + 2139868187500 * (Z - (0:ℝ)) * ((14/25:ℝ) - Z) ^ (3:ℕ) * (w - (0:ℝ)) ^ (6:ℕ) + 239257812500000 * (Z - (0:ℝ)) ^ (2:ℕ) * ((14/25:ℝ) - Z) ^ (2:ℕ) * ((4/25:ℝ) - w) ^ (6:ℕ) + 1464257812500000 * (Z - (0:ℝ)) ^ (2:ℕ) * ((14/25:ℝ) - Z) ^ (2:ℕ) * (w - (0:ℝ)) * ((4/25:ℝ) - w) ^ (5:ℕ) + 3764657226562500 * (Z - (0:ℝ)) ^ (2:ℕ) * ((14/25:ℝ) - Z) ^ (2:ℕ) * (w - (0:ℝ)) ^ (2:ℕ) * ((4/25:ℝ) - w) ^ (4:ℕ) + 5173347460937500 * (Z - (0:ℝ)) ^ (2:ℕ) * ((14/25:ℝ) - Z) ^ (2:ℕ) * (w - (0:ℝ)) ^ (3:ℕ) * ((4/25:ℝ) - w) ^ (3:ℕ) + 3980992675781250 * (Z - (0:ℝ)) ^ (2:ℕ) * ((14/25:ℝ) - Z) ^ (2:ℕ) * (w - (0:ℝ)) ^ (4:ℕ) * ((4/25:ℝ) - w) ^ (2:ℕ) + 1616287687500000 * (Z - (0:ℝ)) ^ (2:ℕ) * ((14/25:ℝ) - Z) ^ (2:ℕ) * (w - (0:ℝ)) ^ (5:ℕ) * ((4/25:ℝ) - w) + 268705310093750 * (Z - (0:ℝ)) ^ (2:ℕ) * ((14/25:ℝ) - Z) ^ (2:ℕ) * (w - (0:ℝ)) ^ (6:ℕ) + 746484375000000 * (Z - (0:ℝ)) ^ (3:ℕ) * ((14/25:ℝ) - Z) * ((4/25:ℝ) - w) ^ (6:ℕ) + 4472015625000000 * (Z - (0:ℝ)) ^ (3:ℕ) * ((14/25:ℝ) - Z) * (w - (0:ℝ)) * ((4/25:ℝ) - w) ^ (5:ℕ) + 11195007812500000 * (Z - (0:ℝ)) ^ (3:ℕ) * ((14/25:ℝ) - Z) * (w - (0:ℝ)) ^ (2:ℕ) * ((4/25:ℝ) - w) ^ (4:ℕ) + 14965526171875000 * (Z - (0:ℝ)) ^ (3:ℕ) * ((14/25:ℝ) - Z) * (w - (0:ℝ)) ^ (3:ℕ) * ((4/25:ℝ) - w) ^ (3:ℕ) + 11246210742187500 * (Z - (0:ℝ)) ^ (3:ℕ) * ((14/25:ℝ) - Z) * (w - (0:ℝ)) ^ (4:ℕ) * ((4/25:ℝ) - w) ^ (2:ℕ) + 4495674343750000 * (Z - (0:ℝ)) ^ (3:ℕ) * ((14/25:ℝ) - Z) * (w - (0:ℝ)) ^ (5:ℕ) * ((4/25:ℝ) - w) + 745326586937500 * (Z - (0:ℝ)) ^ (3:ℕ) * ((14/25:ℝ) - Z) * (w - (0:ℝ)) ^ (6:ℕ) + 657289062500000 * (Z - (0:ℝ)) ^ (4:ℕ) * ((4/25:ℝ) - w) ^ (6:ℕ) + 3908132812500000 * (Z - (0:ℝ)) ^ (4:ℕ) * (w - (0:ℝ)) * ((4/25:ℝ) - w) ^ (5:ℕ) + 9693775878906250 * (Z - (0:ℝ)) ^ (4:ℕ) * (w - (0:ℝ)) ^ (2:ℕ) * ((4/25:ℝ) - w) ^ (4:ℕ) + 12832181738281250 * (Z - (0:ℝ)) ^ (4:ℕ) * (w - (0:ℝ)) ^ (3:ℕ) * ((4/25:ℝ) - w) ^ (3:ℕ) + 9555079248046875 * (Z - (0:ℝ)) ^ (4:ℕ) * (w - (0:ℝ)) ^ (4:ℕ) * ((4/25:ℝ) - w) ^ (2:ℕ) + 3792030109375000 * (Z - (0:ℝ)) ^ (4:ℕ) * (w - (0:ℝ)) ^ (5:ℕ) * ((4/25:ℝ) - w) + 626153814703125 * (Z - (0:ℝ)) ^ (4:ℕ) * (w - (0:ℝ)) ^ (6:ℕ) := by ring
  rw [← e] at hk
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 629407744)).1 hk

set_option maxHeartbeats 4000000 in
lemma E1Z_all (Z w : ℝ) (h1 : (-1/2:ℝ) ≤ Z) (h2 : Z ≤ (14/25:ℝ)) (h3 : (0:ℝ) ≤ w) (h4 : w ≤ (4/25:ℝ)) :
    0 ≤ 4*Z^4 - 6*Z^3*w + 4*Z^3 + 27*Z^2*w^2/8 + 3*Z^2*w/2 + 2*Z^2 - 999*Z*w^3/160 - 9*Z*w^2/16 - 729*w^6/100 + 243*w^5/40 - 16443*w^4/5120 - 783*w^3/640 + 17*w^2/32 := by
  rcases le_total Z (0:ℝ) with h1 | h1
  · exact E1Z_box0 Z w (by linarith) (by linarith) (by linarith) (by linarith)
  · exact E1Z_box1 Z w (by linarith) (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 4000000 in
lemma Q8_pos (t : ℝ) (h0 : (0:ℝ) ≤ t) (h1 : t ≤ (6/5:ℝ)) : 0 ≤ t^22/22143375000 - t^20/1180980000 + t^18/87480000 - 283*t^16/3149280000 + 923*t^14/1679616000 - 4267*t^12/2239488000 + 5813*t^10/1119744000 + t^8/4147200 + 53*t^6/1036800 - 2287*t^4/23950080 + 269*t^2/226800 + 17/2520 := by
  have key : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ 2786517143249511718750 * Y ^ (22:ℕ) + 61303377151489257812500 * X * Y ^ (21:ℕ) + 644390940666198730468750 * X ^ (2:ℕ) * Y ^ (20:ℕ) + 4305346012115478515625000 * X ^ (3:ℕ) * Y ^ (19:ℕ) + 20517332422733306884765625 * X ^ (4:ℕ) * Y ^ (18:ℕ) + 74182918095588684082031250 * X ^ (5:ℕ) * Y ^ (17:ℕ) + 211316006254863739013671875 * X ^ (6:ℕ) * Y ^ (16:ℕ) + 486095819087219238281250000 * X ^ (7:ℕ) * Y ^ (15:ℕ) + 918146304524482727050781250 * X ^ (8:ℕ) * Y ^ (14:ℕ) + 1440092752951522827148437500 * X ^ (9:ℕ) * Y ^ (13:ℕ) + 1889356014910703186035156250 * X ^ (10:ℕ) * Y ^ (12:ℕ) + 2081863725485872314453125000 * X ^ (11:ℕ) * Y ^ (11:ℕ) + 1929159187594989667968750000 * X ^ (12:ℕ) * Y ^ (10:ℕ) + 1501310264247574902343750000 * X ^ (13:ℕ) * Y ^ (9:ℕ) + 977154022934138665429687500 * X ^ (14:ℕ) * Y ^ (8:ℕ) + 528042218023354635937500000 * X ^ (15:ℕ) * Y ^ (7:ℕ) + 234253552546957499887500000 * X ^ (16:ℕ) * Y ^ (6:ℕ) + 83902304860751033700000000 * X ^ (17:ℕ) * Y ^ (5:ℕ) + 23671621690872469232125000 * X ^ (18:ℕ) * Y ^ (4:ℕ) + 5066436551609106428500000 * X ^ (19:ℕ) * Y ^ (3:ℕ) + 773450462604478380724375 * X ^ (20:ℕ) * Y ^ (2:ℕ) + 75064393838217104448750 * X ^ (21:ℕ) * Y + 3482287472548728904193 * X ^ (22:ℕ) := by
    intro X Y hX hY; positivity
  have hk := key _ _ (by linarith : (0:ℝ) ≤ t - (0:ℝ)) (by linarith : (0:ℝ) ≤ (6/5:ℝ) - t)
  have e : (22803460190672781312000000:ℝ) * (t^22/22143375000 - t^20/1180980000 + t^18/87480000 - 283*t^16/3149280000 + 923*t^14/1679616000 - 4267*t^12/2239488000 + 5813*t^10/1119744000 + t^8/4147200 + 53*t^6/1036800 - 2287*t^4/23950080 + 269*t^2/226800 + 17/2520) = 2786517143249511718750 * ((6/5:ℝ) - t) ^ (22:ℕ) + 61303377151489257812500 * (t - (0:ℝ)) * ((6/5:ℝ) - t) ^ (21:ℕ) + 644390940666198730468750 * (t - (0:ℝ)) ^ (2:ℕ) * ((6/5:ℝ) - t) ^ (20:ℕ) + 4305346012115478515625000 * (t - (0:ℝ)) ^ (3:ℕ) * ((6/5:ℝ) - t) ^ (19:ℕ) + 20517332422733306884765625 * (t - (0:ℝ)) ^ (4:ℕ) * ((6/5:ℝ) - t) ^ (18:ℕ) + 74182918095588684082031250 * (t - (0:ℝ)) ^ (5:ℕ) * ((6/5:ℝ) - t) ^ (17:ℕ) + 211316006254863739013671875 * (t - (0:ℝ)) ^ (6:ℕ) * ((6/5:ℝ) - t) ^ (16:ℕ) + 486095819087219238281250000 * (t - (0:ℝ)) ^ (7:ℕ) * ((6/5:ℝ) - t) ^ (15:ℕ) + 918146304524482727050781250 * (t - (0:ℝ)) ^ (8:ℕ) * ((6/5:ℝ) - t) ^ (14:ℕ) + 1440092752951522827148437500 * (t - (0:ℝ)) ^ (9:ℕ) * ((6/5:ℝ) - t) ^ (13:ℕ) + 1889356014910703186035156250 * (t - (0:ℝ)) ^ (10:ℕ) * ((6/5:ℝ) - t) ^ (12:ℕ) + 2081863725485872314453125000 * (t - (0:ℝ)) ^ (11:ℕ) * ((6/5:ℝ) - t) ^ (11:ℕ) + 1929159187594989667968750000 * (t - (0:ℝ)) ^ (12:ℕ) * ((6/5:ℝ) - t) ^ (10:ℕ) + 1501310264247574902343750000 * (t - (0:ℝ)) ^ (13:ℕ) * ((6/5:ℝ) - t) ^ (9:ℕ) + 977154022934138665429687500 * (t - (0:ℝ)) ^ (14:ℕ) * ((6/5:ℝ) - t) ^ (8:ℕ) + 528042218023354635937500000 * (t - (0:ℝ)) ^ (15:ℕ) * ((6/5:ℝ) - t) ^ (7:ℕ) + 234253552546957499887500000 * (t - (0:ℝ)) ^ (16:ℕ) * ((6/5:ℝ) - t) ^ (6:ℕ) + 83902304860751033700000000 * (t - (0:ℝ)) ^ (17:ℕ) * ((6/5:ℝ) - t) ^ (5:ℕ) + 23671621690872469232125000 * (t - (0:ℝ)) ^ (18:ℕ) * ((6/5:ℝ) - t) ^ (4:ℕ) + 5066436551609106428500000 * (t - (0:ℝ)) ^ (19:ℕ) * ((6/5:ℝ) - t) ^ (3:ℕ) + 773450462604478380724375 * (t - (0:ℝ)) ^ (20:ℕ) * ((6/5:ℝ) - t) ^ (2:ℕ) + 75064393838217104448750 * (t - (0:ℝ)) ^ (21:ℕ) * ((6/5:ℝ) - t) + 3482287472548728904193 * (t - (0:ℝ)) ^ (22:ℕ) := by ring
  rw [← e] at hk
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 22803460190672781312000000)).1 hk


noncomputable def EZf (Z w : ℝ) : ℝ := 4*Z^4 - 6*Z^3*w + 4*Z^3 + 27*Z^2*w^2/8 + 3*Z^2*w/2 + 2*Z^2 - 999*Z*w^3/160 - 9*Z*w^2/16 - 729*w^6/100 + 243*w^5/40 - 16443*w^4/5120 - 783*w^3/640 + 17*w^2/32

lemma rexp_le (x : ℝ) (hx : |x| ≤ 6) :
    Real.exp x ≤ (∑ m ∈ Finset.range 12, x ^ m / (m.factorial : ℝ)) + |x| ^ 12 / (Nat.factorial 12 : ℝ) * 2 := by
  have hb : ‖(x:ℂ)‖ / ((Nat.succ 12 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by positivity)]
    push_cast; linarith
  have h := Complex.exp_bound' hb
  have e : Complex.exp (x:ℂ) - ∑ m ∈ Finset.range 12, (x:ℂ) ^ m / (m.factorial : ℂ)
      = ((Real.exp x - ∑ m ∈ Finset.range 12, x ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_exp]; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at h
  linarith [le_abs_self (Real.exp x - ∑ m ∈ Finset.range 12, x ^ m / (m.factorial : ℝ))]

lemma cosh_le (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 6/5) :
    Real.cosh t ≤ 1 + t ^ 2 / 2 + t ^ 4 / 24 + t ^ 6 / 720 + t ^ 8 / 40320 + t ^ 10 / 3628800
      + 2 * t ^ 12 / 479001600 := by
  have e1 := rexp_le t (by rw [abs_of_nonneg h0]; linarith)
  have e2 := rexp_le (-t) (by rw [abs_neg, abs_of_nonneg h0]; linarith)
  rw [abs_neg, abs_of_nonneg h0] at e2
  rw [abs_of_nonneg h0] at e1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at e1 e2
  norm_num [Nat.factorial] at e1 e2
  rw [Real.cosh_eq]
  ring_nf at e1 e2 ⊢
  linarith

lemma logcosh_le_G1 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 6/5) :
    Real.log (Real.cosh t) ≤ t ^ 2 / 2 - t ^ 4 / 12 + t ^ 6 / 45 := by
  have hG0 : 0 ≤ t ^ 2 / 2 - t ^ 4 / 12 + t ^ 6 / 45 := by
    have : t ^ 2 / 2 - t ^ 4 / 12 + t ^ 6 / 45 = t ^ 2 * ((t ^ 2 - 15 / 8) ^ 2 / 45 + 27 / 64) := by ring
    rw [this]; positivity
  rw [Real.log_le_iff_le_exp (Real.cosh_pos t)]
  have hs := Real.sum_le_exp_of_nonneg hG0 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  norm_num [Nat.factorial] at hs
  have hc := cosh_le t h0 h1
  have hq := Q8_pos t h0 h1
  have h8 : 0 ≤ t ^ 8 * (t^22/22143375000 - t^20/1180980000 + t^18/87480000 - 283*t^16/3149280000 + 923*t^14/1679616000 - 4267*t^12/2239488000 + 5813*t^10/1119744000 + t^8/4147200 + 53*t^6/1036800 - 2287*t^4/23950080 + 269*t^2/226800 + 17/2520) := mul_nonneg (pow_nonneg h0 8) hq
  have e : (1 + (t ^ 2 / 2 - t ^ 4 / 12 + t ^ 6 / 45) + (t ^ 2 / 2 - t ^ 4 / 12 + t ^ 6 / 45) ^ 2 / 2
      + (t ^ 2 / 2 - t ^ 4 / 12 + t ^ 6 / 45) ^ 3 / 6 + (t ^ 2 / 2 - t ^ 4 / 12 + t ^ 6 / 45) ^ 4 / 24
      + (t ^ 2 / 2 - t ^ 4 / 12 + t ^ 6 / 45) ^ 5 / 120)
      - (1 + t ^ 2 / 2 + t ^ 4 / 24 + t ^ 6 / 720 + t ^ 8 / 40320 + t ^ 10 / 3628800
      + 2 * t ^ 12 / 479001600) = t ^ 8 * (t^22/22143375000 - t^20/1180980000 + t^18/87480000 - 283*t^16/3149280000 + 923*t^14/1679616000 - 4267*t^12/2239488000 + 5813*t^10/1119744000 + t^8/4147200 + 53*t^6/1036800 - 2287*t^4/23950080 + 269*t^2/226800 + 17/2520) := by ring
  nlinarith [hs, hc, h8, e]

lemma logcosh_le_tail (t : ℝ) (h0 : 0 ≤ t) :
    Real.log (Real.cosh t) ≤ t - 6931 / 10000 + 1 / (1 + 2 * t + 2 * t ^ 2 + 4 / 3 * t ^ 3) := by
  have hD : 0 < 1 + 2 * t + 2 * t ^ 2 + 4 / 3 * t ^ 3 := by positivity
  have hc : Real.cosh t = Real.exp t * ((1 + Real.exp (-(2 * t))) / 2) := by
    rw [Real.cosh_eq]
    have : Real.exp (-t) = Real.exp t * Real.exp (-(2 * t)) := by rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  have hpos : 0 < (1 + Real.exp (-(2 * t))) / 2 := by positivity
  rw [hc, Real.log_mul (Real.exp_pos t).ne' hpos.ne', Real.log_exp,
    Real.log_div (by positivity) (by norm_num)]
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-(2 * t)))
  have h2 := Real.log_two_gt_d9
  have he : Real.exp (-(2 * t)) ≤ 1 / (1 + 2 * t + 2 * t ^ 2 + 4 / 3 * t ^ 3) := by
    have hs := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * t) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
    norm_num [Nat.factorial] at hs
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le hD
    nlinarith [hs]
  linarith

lemma m6_eq (a b : ℝ) : Real.log ((Real.exp (6 * a) + Real.exp (6 * b)) / 2) / 6
    = (a + b) / 2 + Real.log (Real.cosh (3 * (a - b))) / 6 := by
  have e1 : Real.exp (6 * a) = Real.exp (3 * (a + b)) * Real.exp (3 * (a - b)) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (6 * b) = Real.exp (3 * (a + b)) * Real.exp (-(3 * (a - b))) := by
    rw [← Real.exp_add]; ring_nf
  have h : (Real.exp (6 * a) + Real.exp (6 * b)) / 2 = Real.exp (3 * (a + b)) * Real.cosh (3 * (a - b)) := by
    rw [Real.cosh_eq, e1, e2]; ring
  rw [h, Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]; ring

set_option maxHeartbeats 4000000 in
lemma m6_sq_le_ord {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (hab : b ≤ a) :
    (Real.log ((Real.exp (6 * a) + Real.exp (6 * b)) / 2) / 6) ^ 2
      ≤ a ^ 4 + b ^ 4 + 1 / 8 + (a - 1 / 2) ^ 4 + (b - 1 / 2) ^ 4 := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  rw [m6_eq]
  have hL0 : 0 ≤ Real.log (Real.cosh (3 * (a - b))) := Real.log_nonneg (Real.one_le_cosh _)
  rcases le_total (3 * (a - b)) (6 / 5) with hs | hs
  · have hL := logcosh_le_G1 (3 * (a - b)) (by linarith) hs
    have hMB : (a + b) / 2 + Real.log (Real.cosh (3 * (a - b))) / 6 ≤
        (a + b) / 2 + ((3 * (a - b)) ^ 2 / 2 - (3 * (a - b)) ^ 4 / 12 + (3 * (a - b)) ^ 6 / 45) / 6 := by
      linarith
    have hsq := pow_le_pow_left₀ (by linarith) hMB 2
    have hE := E1Z_all ((a + b) / 2 - 1 / 2 + 3 * (a - b) ^ 2 / 8) ((a - b) ^ 2) (by nlinarith)
      (by nlinarith) (by positivity) (by nlinarith)
    have eE : EZf ((a + b) / 2 - 1 / 2 + 3 * (a - b) ^ 2 / 8) ((a - b) ^ 2) =
        a ^ 4 + b ^ 4 + 1 / 8 + (a - 1 / 2) ^ 4 + (b - 1 / 2) ^ 4 -
        ((a + b) / 2 + ((3 * (a - b)) ^ 2 / 2 - (3 * (a - b)) ^ 4 / 12 + (3 * (a - b)) ^ 6 / 45) / 6) ^ 2 := by
      unfold EZf; ring
    have hE' : 0 ≤ EZf ((a + b) / 2 - 1 / 2 + 3 * (a - b) ^ 2 / 8) ((a - b) ^ 2) := by unfold EZf; exact hE
    linarith
  · have hL := logcosh_le_tail (3 * (a - b)) (by linarith)
    have hD : 0 < 1 + 2 * (3 * (a - b)) + 2 * (3 * (a - b)) ^ 2 + 4 / 3 * (3 * (a - b)) ^ 3 := by
      have : 0 ≤ a - b := by linarith
      positivity
    have hMB : (a + b) / 2 + Real.log (Real.cosh (3 * (a - b))) / 6 ≤
        (a + b) / 2 + (3 * (a - b) - 6931 / 10000 +
          1 / (1 + 2 * (3 * (a - b)) + 2 * (3 * (a - b)) ^ 2 + 4 / 3 * (3 * (a - b)) ^ 3)) / 6 := by
      linarith
    have hsq := pow_le_pow_left₀ (by linarith) hMB 2
    exact hsq.trans (exp6_tail_sq_le a b b0 a1 (by linarith))

lemma m6_sq_le {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    (Real.log ((Real.exp (6 * a) + Real.exp (6 * b)) / 2) / 6) ^ 2
      ≤ a ^ 4 + b ^ 4 + 1 / 8 + (a - 1 / 2) ^ 4 + (b - 1 / 2) ^ 4 := by
  rcases le_total b a with h | h
  · exact m6_sq_le_ord ha hb h
  · have := m6_sq_le_ord hb ha h
    rw [add_comm (Real.exp (6 * b))] at this
    linarith

lemma m6_le_max {a b : ℝ} : Real.log ((Real.exp (6 * a) + Real.exp (6 * b)) / 2) / 6 ≤ max a b := by
  have h1 : Real.exp (6 * a) ≤ Real.exp (6 * max a b) := Real.exp_le_exp.2 (by nlinarith [le_max_left a b])
  have h2 : Real.exp (6 * b) ≤ Real.exp (6 * max a b) := Real.exp_le_exp.2 (by nlinarith [le_max_right a b])
  have hp : 0 < (Real.exp (6 * a) + Real.exp (6 * b)) / 2 := by positivity
  have : Real.log ((Real.exp (6 * a) + Real.exp (6 * b)) / 2) ≤ 6 * max a b := by
    rw [Real.log_le_iff_le_exp hp]; linarith
  linarith

noncomputable def phi4 (x : ℝ) : ℝ := -(x - 1 / 2) - (x - 1 / 2) ^ 2 - 2 * (x - 1 / 2) ^ 3

lemma phi4_abs {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |phi4 x| ≤ 1 := by
  obtain ⟨h0, h1⟩ := hx
  have hy1 : -(1/2 : ℝ) ≤ x - 1 / 2 := by linarith
  have hy2 : x - 1 / 2 ≤ 1 / 2 := by linarith
  have hsq : (x - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  unfold phi4
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - 1 / 2), mul_nonneg (sub_nonneg.2 hy2) (sq_nonneg (x - 1/2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ x - 1 / 2 + 1 / 2) (sq_nonneg (x - 1/2))]

lemma measurable_phi4 : Measurable phi4 := by
  unfold phi4; fun_prop

lemma q0 (a b : ℝ) : a ^ 4 + b ^ 4 + 1 / 8 + (a - 1 / 2) ^ 4 + (b - 1 / 2) ^ 4 = 1 / 4 - phi4 a * a - phi4 b * b := by
  unfold phi4; ring

lemma q1 (a b : ℝ) : (1 - (a + b) / 2) ^ 2 ≤ 1 / 4 + phi4 a * (1 - a) + phi4 b * (1 - b) := by
  have e : 1 / 4 + phi4 a * (1 - a) + phi4 b * (1 - b) - (1 - (a + b) / 2) ^ 2 =
      (a - b) ^ 2 / 4 + 2 * ((a - 1/2) ^ 2) ^ 2 + 2 * ((b - 1/2) ^ 2) ^ 2 := by
    unfold phi4; ring
  nlinarith [sq_nonneg (a - b), sq_nonneg ((a - 1/2) ^ 2), sq_nonneg ((b - 1/2) ^ 2)]

end ExpSand

/-- **Aggregators between the arithmetic mean and the exponential mean `M_6` are general-minimax**,
where `M_6(x₁,x₂) = (1/6) log((e^{6x₁} + e^{6x₂})/2)`. -/
theorem RegGen_arith_exp6_sandwich_aux (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hsand : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      (x₁ + x₂) / 2 ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ Real.log ((Real.exp (6 * x₁) + Real.exp (6 * x₂)) / 2) / 6) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by
  have hf1 : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, f a b ≤ 1 := by
    intro a ha b hb
    exact (hsand a ha b hb).2.trans (ExpSand.m6_le_max.trans (max_le ha.2 hb.2))
  have hf : IsAggFn f := by
    intro a ha b hb
    exact ⟨le_trans (by linarith [ha.1, hb.1]) (hsand a ha b hb).1, hf1 a ha b hb⟩
  refine le_antisymm ((RegGen_multiplier_certificate.{u}).1 f ExpSand.phi4 1 hf hfm
    ExpSand.measurable_phi4 (fun x hx => ExpSand.phi4_abs hx) ?_) ?_
  · intro a ha b hb
    obtain ⟨h1, h2⟩ := hsand a ha b hb
    have hf0 : 0 ≤ f a b := le_trans (by linarith [ha.1, hb.1]) h1
    constructor
    · rw [← ExpSand.q0]
      exact (pow_le_pow_left₀ hf0 h2 2).trans (ExpSand.m6_sq_le ha hb)
    · have k1 : 0 ≤ 1 - f a b := by linarith [hf1 a ha b hb]
      have k2 : 1 - f a b ≤ 1 - (a + b) / 2 := by linarith
      exact (pow_le_pow_left₀ k1 k2 2).trans (ExpSand.q1 a b)
  · have hm : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨h1, h2⟩ := hsand _ hm _ hm
    have hs : Real.log ((Real.exp (6 * (1 / 2 : ℝ)) + Real.exp (6 * (1 / 2))) / 2) / 6 = 1 / 2 := by
      rw [show (Real.exp (6 * (1 / 2 : ℝ)) + Real.exp (6 * (1 / 2))) / 2 = Real.exp (6 * (1 / 2)) by ring,
        Real.log_exp]; norm_num
    rw [hs] at h2
    have e : f (1 / 2) (1 / 2) = 1 / 2 := by norm_num at h1 h2; linarith
    have h := (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).2
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) h
    rw [e]; norm_num

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hsand : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      (x₁ + x₂) / 2 ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ Real.log ((Real.exp (6 * x₁) + Real.exp (6 * x₂)) / 2) / 6) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) :=
  RegGen_arith_exp6_sandwich_aux.{u} f hfm hsand
