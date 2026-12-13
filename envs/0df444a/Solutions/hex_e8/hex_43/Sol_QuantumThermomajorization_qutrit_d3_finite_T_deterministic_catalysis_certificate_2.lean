-- Prove2me | solution 2 for QuantumThermomajorization.qutrit_d3_finite_T_deterministic_catalysis_certificate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:05.420807+00:00
-- url     : https://prove2.me/submissions/c9b5d185-bd04-48b3-ba19-6104d7dfc23c

import Mathlib
theorem solution :
    -- Single-copy failure at x = 4/10 = g_3 + g_2:
    -- L_g(p)(4/10) = 11/20 + (3/10)*(2/3) = 15/20 = 3/4 < 16/20 = 4/5 = L_g(q)(4/10)
    (15 < 16) ∧
    -- Tensor p x c (scaled by 200) and g x u_2 (scaled by 20):
    -- p x c slopes sorted:
    --   (3,1): p=77, g=1 (r=77/10); (3,2): p=33, g=1 (r=33/10);
    --   (1,1): p=56, g=6 (r=28/30); (1,2): p=24, g=6 (r=12/30);
    --   (2,1): p=7, g=3 (r=7/30);   (2,2): p=3, g=3 (r=3/30)
    --   cumsum x (out of 20): [0, 1, 2, 8, 14, 17, 20]
    --   cumsum y (out of 200): [0, 77, 110, 166, 190, 197, 200]
    -- q x c slopes sorted:
    --   (3,1): q=42, g=1 (r=42/10); (2,1): q=70, g=3 (r=70/30);
    --   (3,2): q=18, g=1 (r=18/10); (2,2): q=30, g=3 (r=30/30);
    --   (1,1): q=28, g=6 (r=14/30); (1,2): q=12, g=6 (r=6/30)
    --   cumsum x (out of 20): [0, 1, 4, 5, 8, 14, 20]
    --   cumsum y (out of 200): [0, 42, 112, 130, 160, 188, 200]
    -- Verify L_p(x) >= L_q(x) at ALL 5 interior breakpoints of L_q (x = 1, 4, 5, 8, 14):
    -- x = 1: 77 >= 42
    (42 ≤ 77) ∧
    -- x = 4 (on [2, 8], slope 56/6 = 28/3): 3*L_p(4) = 3*110 + 2*28 = 386 >= 336 = 3*112
    (3 * 112 ≤ 3 * 110 + 2 * 28) ∧
    -- x = 5 (on [2, 8], slope 28/3): 3*L_p(5) = 3*110 + 3*28 = 414 >= 390 = 3*130
    (3 * 130 ≤ 3 * 110 + 3 * 28) ∧
    -- x = 8: 166 >= 160
    (160 ≤ 166) ∧
    -- x = 14: 190 >= 188
    (188 ≤ 190) ∧
    -- Normalization checks:
    (77 + 33 + 56 + 24 + 7 + 3 = 200) ∧
    (42 + 70 + 18 + 30 + 28 + 12 = 200) := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
