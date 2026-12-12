-- Prove2me | solution 1 for SandpileSharpHessianExt.extended_asymmetric_polytope_impossibility
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:18:51.923995+00:00
-- url     : https://prove2.me/submissions/2bf2d16f-3cac-4ed2-b0b9-e478daf05333

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT
import Theorems.hex_1c.hex_79.Thm_SandpileSharpHessianExt_nonneg_of_gt_neg_two_S
import Theorems.hex_0b.hex_81.Thm_SandpileSharpHessianExt_pos_of_gt_zero_two_S

open SandpileSharpHessianExt

theorem solution
    (S α β γ b1 b2 : Int)
    (hS : 1 ≤ S)
    (hb1_lo : -S ≤ 2 * b1) (hb1_hi : 2 * b1 ≤ S)
    (hb2_lo : -S ≤ 2 * b2) (hb2_hi : 2 * b2 ≤ S)
    (h_alpha_gt_m1 : -S < α)
    (h_gamma : -S < 2 * γ)
    (h_diag_plus : -2 * S < α + γ + 2 * β)
    (h_diag_minus : 0 < α + γ - 2 * β)
    (h_ext_minus : -S < 3 * α + γ - 2 * β)
    (h_ext_plus : -3 * S ≤ 3 * α + γ + 2 * β)
    (g : Int × Int → Int)
    (hg0 : g (0, 0) = 0)
    (hsup0 : g (1, 0) + g (-1, 0) + g (0, 1) + g (0, -1) ≤ 4 * g (0, 0))
    (hsup10 : g (0, 0) + g (2, 0) + g (1, 1) + g (1, -1) ≤ 4 * g (1, 0))
    (hsupm10 : g (0, 0) + g (-2, 0) + g (-1, 1) + g (-1, -1) ≤ 4 * g (-1, 0))
    (hsup01 : g (0, 0) + g (1, 1) + g (-1, 1) + g (0, 2) ≤ 4 * g (0, 1))
    (hsup0m1 : g (0, 0) + g (1, -1) + g (-1, -1) + g (0, -2) ≤ 4 * g (0, -1))
    (hlb10 : α + 2 * b1 ≤ 2 * S * g (1, 0))
    (hlbm10 : α - 2 * b1 ≤ 2 * S * g (-1, 0))
    (hlb01 : γ + 2 * b2 ≤ 2 * S * g (0, 1))
    (hlb0m1 : γ - 2 * b2 ≤ 2 * S * g (0, -1))
    (hlb1m1 : α - 2 * β + γ + 2 * b1 - 2 * b2 ≤ 2 * S * g (1, -1))
    (hlbm11 : α - 2 * β + γ - 2 * b1 + 2 * b2 ≤ 2 * S * g (-1, 1))
    (hlb11 : α + 2 * β + γ + 2 * b1 + 2 * b2 ≤ 2 * S * g (1, 1))
    (hlbm1m1 : α + 2 * β + γ - 2 * b1 - 2 * b2 ≤ 2 * S * g (-1, -1))
    (hlb20 : 4 * α + 4 * b1 ≤ 2 * S * g (2, 0))
    (hlbm20 : 4 * α - 4 * b1 ≤ 2 * S * g (-2, 0))
    (hlb02 : 4 * γ + 4 * b2 ≤ 2 * S * g (0, 2))
    (hlb0m2 : 4 * γ - 4 * b2 ≤ 2 * S * g (0, -2)) :
    False := by
  have h10_ge : 0 ≤ g (1, 0) := nonneg_of_gt_neg_two_S hS (by omega)
  have hm10_ge : 0 ≤ g (-1, 0) := nonneg_of_gt_neg_two_S hS (by omega)
  have h01_ge : 0 ≤ g (0, 1) := nonneg_of_gt_neg_two_S hS (by omega)
  have h0m1_ge : 0 ≤ g (0, -1) := nonneg_of_gt_neg_two_S hS (by omega)
  have h10_0 : g (1, 0) = 0 := by omega
  have hm10_0 : g (-1, 0) = 0 := by omega
  have h01_0 : g (0, 1) = 0 := by omega
  have h0m1_0 : g (0, -1) = 0 := by omega
  by_cases hdiff : 0 ≤ b1 - b2
  · have hg1m1 : 1 ≤ g (1, -1) := pos_of_gt_zero_two_S hS (by omega)
    by_cases hsum : 0 ≤ b1 + b2
    · have hg11 : 0 ≤ g (1, 1) := nonneg_of_gt_neg_two_S hS (by omega)
      by_cases h20 : -2 * S < 4 * α + 4 * b1
      · have hg20 : 0 ≤ g (2, 0) := nonneg_of_gt_neg_two_S hS (by omega)
        omega
      · by_cases hb2 : 0 ≤ b2
        · have hgm11 : 1 ≤ g (-1, 1) := pos_of_gt_zero_two_S hS (by omega)
          have hg02 : 0 ≤ g (0, 2) := nonneg_of_gt_neg_two_S hS (by omega)
          omega
        · have hgm1m1 : 0 ≤ g (-1, -1) := nonneg_of_gt_neg_two_S hS (by omega)
          have hg0m2 : 0 ≤ g (0, -2) := nonneg_of_gt_neg_two_S hS (by omega)
          omega
    · have hg0m2 : 0 ≤ g (0, -2) := nonneg_of_gt_neg_two_S hS (by omega)
      have hgm1m1 : 0 ≤ g (-1, -1) := nonneg_of_gt_neg_two_S hS (by omega)
      omega
  · have hgm11 : 1 ≤ g (-1, 1) := pos_of_gt_zero_two_S hS (by omega)
    by_cases hsum : 0 ≤ b1 + b2
    · have hg02 : 0 ≤ g (0, 2) := nonneg_of_gt_neg_two_S hS (by omega)
      have hg11 : 0 ≤ g (1, 1) := nonneg_of_gt_neg_two_S hS (by omega)
      omega
    · have hgm1m1 : 0 ≤ g (-1, -1) := nonneg_of_gt_neg_two_S hS (by omega)
      by_cases hm20 : -2 * S < 4 * α - 4 * b1
      · have hgm20 : 0 ≤ g (-2, 0) := nonneg_of_gt_neg_two_S hS (by omega)
        omega
      · by_cases hb2 : b2 ≤ 0
        · have hg1m1 : 1 ≤ g (1, -1) := pos_of_gt_zero_two_S hS (by omega)
          have hg0m2 : 0 ≤ g (0, -2) := nonneg_of_gt_neg_two_S hS (by omega)
          omega
        · have hg11 : 0 ≤ g (1, 1) := nonneg_of_gt_neg_two_S hS (by omega)
          have hg02 : 0 ≤ g (0, 2) := nonneg_of_gt_neg_two_S hS (by omega)
          omega
