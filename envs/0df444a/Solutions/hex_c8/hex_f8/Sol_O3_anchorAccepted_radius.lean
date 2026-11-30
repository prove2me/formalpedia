-- Prove2me | solution 1 for O3.anchorAccepted_radius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:21:15.042403+00:00
-- url     : https://prove2.me/submissions/516fb319-befd-45ec-949a-3b6ad6bbed4e

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_15.hex_ca.Def_O3_Anchor
import Theorems.hex_f8.hex_95.Thm_O3_holderConjugate_conjugateExponent
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_17.hex_38.Thm_O3_pairing_comm
import Theorems.hex_84.hex_1e.Thm_O3_pairing_le_lpNorm_mul
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d : ℕ} {p : ℝ} (hp : 1 < p)
    {f : Point d → ℝ} {grad : Point d → Point d}
    (hconv : FirstOrderConvex f grad)
    {x₀ xstar y : Point d} {G D R : ℝ}
    (hmin : ∀ x, f xstar ≤ f x)
    (hG : G = lpNorm (conjugateExponent p) (grad x₀))
    (hGpos : 0 < G)
    (hR : lpNorm p (xstar - x₀) ≤ R)
    (haccept : AnchorTest f x₀ G D y) :
    D ≤ 2 * R := by
  have hpq := holderConjugate_conjugateExponent hp
  have hpair :
      -G * R ≤ pairing (grad x₀) (xstar - x₀) := by
    have hholder := pairing_le_lpNorm_mul hpq (xstar - x₀) (-(grad x₀))
    rw [pairing_neg_right, lpNorm_neg, ← hG] at hholder
    have hnorm : 0 ≤ lpNorm p (xstar - x₀) := lpNorm_nonneg _ _
    have hGR : G * lpNorm p (xstar - x₀) ≤ G * R :=
      mul_le_mul_of_nonneg_left hR hGpos.le
    rw [pairing_comm]
    linarith
  have hlow : f x₀ - G * R ≤ f xstar := by
    have := hconv x₀ xstar
    linarith
  have hchain : f x₀ - G * R ≤ f x₀ - G * D / 2 :=
    hlow.trans ((hmin y).trans haccept)
  have : G * D ≤ 2 * (G * R) := by linarith
  nlinarith
end O3
