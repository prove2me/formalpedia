-- Prove2me | solution 1 for Helfgott.etaTwo_gx_first_case_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-11T13:11:20.112581+00:00
-- url     : https://prove2.me/submissions/11966b8b-02f2-4425-9f14-1b7132ffabbc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Theorems.hex_76.hex_be.Thm_Helfgott_etaTwo_first_case_core_book_v2
import Theorems.hex_1c.hex_fb.Thm_Helfgott_totient_ratio_Fr_book
open MeasureTheory
open Real
open scoped BigOperators Classical
set_option maxHeartbeats 4000000

open Helfgott

noncomputable def Lbook (t : ℝ) (q : ℕ) : ℝ :=
  (q : ℝ) / Nat.totient q * (13 / 4 * Real.log t + 7.82) + 13.66 * Real.log t + 37.55

lemma rbook_nonneg {x t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ x ^ (1 / 3 : ℝ) / 3) : 0 ≤ Rbook x t := by
  unfold Rbook
  have h4 : 0 < Real.log (4 * t) := Real.log_pos (by linarith)
  have hb : 1 < 9 * x ^ (1 / 3 : ℝ) / (2.004 * t) := by
    rw [one_lt_div (by positivity)]; linarith
  have hl : 0 < Real.log (9 * x ^ (1 / 3 : ℝ) / (2.004 * t)) := Real.log_pos hb
  have hz : 0 ≤ Real.log (1 + Real.log (4 * t) / (2 * Real.log (9 * x ^ (1 / 3 : ℝ) / (2.004 * t)))) :=
    Real.log_nonneg (by
      have := div_pos h4 (by positivity : (0:ℝ) < 2 * Real.log (9 * x ^ (1 / 3 : ℝ) / (2.004 * t)))
      linarith)
  linarith

lemma cube_root_facts2 {x : ℝ} (hx : 2.16e20 ≤ x) :
    6e6 ≤ x ^ (1 / 3 : ℝ) ∧ (x ^ (1 / 3 : ℝ)) ^ 3 = x ∧ x ^ (2 / 3 : ℝ) = (x ^ (1 / 3 : ℝ)) ^ 2 ∧
      x ^ (5 / 6 : ℝ) = (x ^ (1 / 3 : ℝ)) ^ 2 * √(x ^ (1 / 3 : ℝ)) := by
  have hx0 : 0 ≤ x := by linarith
  have h3 : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  refine ⟨?_, h3, ?_, ?_⟩
  · have h6 : (6e6 : ℝ) = ((6e6 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h6]
    exact Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0, ← Real.rpow_mul hx0,
      ← Real.rpow_add' hx0 (by norm_num)]
    norm_num

theorem solution (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * z ^ (2 / 3 : ℝ))
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (3 / 4 * z ^ (2 / 3 : ℝ))))
    (hqT : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6)
    (hr : 670 ≤ max 1 (|δ| / 8) * (q : ℝ)) :
    ‖coordinatedExpSum etaTwo z α‖ ≤ gxbook z (max 1 (|δ| / 8) * (q : ℝ)) * z := by
  set r : ℝ := max 1 (|δ| / 8) * (q : ℝ) with hrdef
  have hr' : 670 ≤ r := hr
  have key := etaTwo_first_case_core_book_v2 z δ a q α hz happrox hq1 hcop hqQ hδ hqT
  obtain ⟨hT, hT3, hT23, hT56⟩ := cube_root_facts2 hz
  have hz0 : 0 < z := by linarith
  have hT0 : 0 < z ^ (1 / 3 : ℝ) := by
    have : (0:ℝ) < 6e6 := by norm_num
    linarith
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hφ0 : (0 : ℝ) < (Nat.totient q : ℝ) := by
    have : 0 < Nat.totient q := Nat.totient_pos.2 (by omega)
    exact_mod_cast this
  have hr0 : (0 : ℝ) < r := by linarith
  have hqr : (q : ℝ) ≤ r := by
    rw [hrdef]; exact le_mul_of_one_le_left hq0.le (le_max_left _ _)
  have hφq : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have hF := totient_ratio_Fr_book q r hq1 hr' hqr
  have hF1 : (1 : ℝ) ≤ Frbook r := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) / Nat.totient q := by
      rw [le_div_iff₀ hφ0]; simpa using hφq
    linarith
  have hF0 : (0 : ℝ) < Frbook r := by linarith
  have hF' : (q : ℝ) ≤ Frbook r * (Nat.totient q : ℝ) := by
    rw [div_le_iff₀ hφ0] at hF; linarith
  have hδ₀ : max 2 (|δ| / 4) * (q : ℝ) = 2 * r := by
    rw [hrdef, ← mul_assoc, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]; ring
  rw [hδ₀] at key
  have h2r : 2 * r ≤ z ^ (1 / 3 : ℝ) / 3 := by
    rw [← hδ₀]
    have hd := hδ
    rw [abs_div, abs_of_pos hz0, div_le_div_iff₀ hz0 (by rw [hT23]; positivity), one_mul] at hd
    rcases le_total 2 (|δ| / 4) with hm | hm
    · rw [max_eq_right hm]
      have hle : |δ| * (q : ℝ) * (3 / 4 * (z ^ (1 / 3 : ℝ)) ^ 2) ≤ z := by
        rw [hT23] at hd; nlinarith
      rw [← hT3] at hle
      have h2 : |δ| * (q : ℝ) ≤ 4 / 3 * z ^ (1 / 3 : ℝ) := by nlinarith
      linarith
    · rw [max_eq_left hm]
      have hq6 : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 := hqT
      linarith
  have hR := rbook_nonneg (x := z) (t := 2 * r) (by linarith) h2r
  have hlog : 0 ≤ Real.log (2 * r) := Real.log_nonneg (by linarith)
  have hA : 0 ≤ Rbook z (2 * r) * Real.log (2 * r) + 0.8764 := by
    have := mul_nonneg hR hlog; linarith
  have hδ₀' : max 2 (|δ| / 4) = 2 * r / (q : ℝ) := by rw [← hδ₀]; field_simp
  have t1 : (Rbook z (2 * r) * Real.log (2 * r) + 0.8764) /
        √(max 2 (|δ| / 4) * (Nat.totient q : ℝ)) * z ≤
      (Rbook z (2 * r) * Real.log (2 * r) + 0.8764) * √(Frbook r) / √(2 * r) * z := by
    gcongr ?_ * z
    rw [div_le_div_iff₀ (by rw [hδ₀']; positivity) (by positivity), mul_assoc,
      ← Real.sqrt_mul hF0.le]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hA
    rw [hδ₀', div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ hq0]
    nlinarith [hF']
  have t3 : 2 * z / (2 * r) * Lbook (2 * r) q ≤ Lgbook (2 * r) / r * z := by
    have hL : Lbook (2 * r) q ≤ Lgbook (2 * r) := by
      unfold Lbook Lgbook
      rw [show 2 * r / 2 = r by ring]
      have hA2 : 0 ≤ 13 / 4 * Real.log (2 * r) + 7.82 := by linarith
      have hm := mul_le_mul_of_nonneg_right hF hA2
      linarith
    rw [show 2 * z / (2 * r) = z / r by field_simp, div_mul_eq_mul_div, div_mul_eq_mul_div,
      mul_comm (Lgbook (2 * r)) z]
    gcongr
  have t4 : z ^ (5 / 6 : ℝ) = z ^ (-1 / 6 : ℝ) * z := by
    conv_lhs => rw [show (5 / 6 : ℝ) = -1 / 6 + 1 by norm_num]
    rw [Real.rpow_add hz0, Real.rpow_one]
  refine key.trans ?_
  unfold gxbook
  rw [t4]
  have e2 : 2.511 * z / √(2 * r) = 2.511 / √(2 * r) * z := by ring
  rw [e2]
  have e3 : (Rbook z (2 * r) * Real.log (2 * r) + 0.8764) * √(Frbook r) / √(2 * r) * z +
      2.511 / √(2 * r) * z =
      ((Rbook z (2 * r) * Real.log (2 * r) + 0.8764) * √(Frbook r) + 2.511) / √(2 * r) * z := by
    ring
  have expand :
      ((Rbook z (2 * r) * Real.log (2 * r) + 0.8764) * √(Frbook r) + 2.511) / √(2 * r) * z +
          Lgbook (2 * r) / r * z + 3.8 * (z ^ (-1 / 6 : ℝ) * z) =
      (((Rbook z (2 * r) * Real.log (2 * r) + 0.8764) * √(Frbook r) + 2.511) / √(2 * r) +
          Lgbook (2 * r) / r + 3.8 * z ^ (-1 / 6 : ℝ)) * z := by ring
  rw [← expand]
  simp only [Lbook] at t3 ⊢
  linarith [t1, t3, e3]
