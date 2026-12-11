-- Prove2me | solution 1 for FixedEntropy20261210.deterministic_two_scales
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Somehow
-- created : 2026-12-10T20:34:20.414068+00:00
-- url     : https://prove2.me/submissions/290d5567-5aa5-4304-9410-59d2c2e42c8e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Theorems.hex_cd.hex_4e.Thm_FixedEntropy20261210_dimension_upper
import Theorems.hex_71.hex_28.Thm_FixedEntropy20261210_quadratic_coordinate_lower
import Theorems.hex_f4.hex_54.Thm_FixedEntropy20261210_polynomial_log_lower
import Theorems.hex_30.hex_fa.Thm_FixedEntropy20261210_mirror_descent_upper

open FixedEntropy20261210

private theorem weakenUpper {d T : ℕ} {L x y : ℝ}
    (hx : Achievable d T L x) (hxy : x ≤ y) : Achievable d T L y := by
  obtain ⟨rule, h⟩ := hx
  exact ⟨rule, fun F hF => (h F hF).trans hxy⟩

theorem solution :
    TightAtScale 2 (fun T L => L / T) ∧
      TightAtScale 3 (fun T L => L * Real.log (T : ℝ) / T) := by
  constructor
  · intro a b ha hab
    obtain ⟨c, t₀, hc, hlow⟩ := quadratic_coordinate_lower a ha
    obtain ⟨C, hC, hupp⟩ := dimension_upper
    have hb : 0 < b := ha.trans_le hab
    have hbLog : 0 ≤ Real.log (1 + b) := Real.log_nonneg (by linarith)
    refine ⟨c, C * (1 + Real.log (1 + b)), t₀, hc, by positivity, ?_⟩
    intro d T L hd hT hT₀ hL hda hdb
    refine ⟨hlow d T L hd hT hT₀ hL hda, weakenUpper (hupp d T L hd hT hL) ?_⟩
    have ht : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have hd' : 0 ≤ (d : ℝ) := by positivity
    have hratio : (d : ℝ) / (T : ℝ)^2 ≤ b := (div_le_iff₀ (by positivity)).2 hdb
    have hlog : Real.log (1 + (d : ℝ) / (T : ℝ)^2) ≤ Real.log (1 + b) :=
      Real.log_le_log (by positivity) (by linarith)
    calc
      _ ≤ (C * (L / T)) * (1 + Real.log (1 + b)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  · intro a b ha hab
    obtain ⟨c, C, t₀, hc, hC, hlow⟩ := polynomial_log_lower
    have hb : 0 < b := ha.trans_le hab
    let K := max 1 (C / a)
    obtain ⟨n, hn⟩ := exists_nat_ge (Real.exp K)
    let M := 3 + Real.log (1 + b) / Real.log 2
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbLog : 0 ≤ Real.log (1 + b) := Real.log_nonneg (by linarith)
    refine ⟨c, M, max (max 2 t₀) n, hc, by dsimp [M]; positivity, ?_⟩
    intro d T L hd hT hbig hL hda hdb
    have h₂ : 2 ≤ T := (le_max_left 2 t₀).trans ((le_max_left _ n).trans hbig)
    have ht₀ : t₀ ≤ T := (le_max_right 2 t₀).trans ((le_max_left _ n).trans hbig)
    have hnT : (n : ℝ) ≤ T := by
      exact_mod_cast ((le_max_right (max 2 t₀) n).trans hbig)
    have ht₂ : (2 : ℝ) ≤ T := by exact_mod_cast h₂
    have ht : 0 < (T : ℝ) := by linarith
    have hlogT : Real.log 2 ≤ Real.log (T : ℝ) := Real.log_le_log (by norm_num) ht₂
    have hK : K ≤ Real.log (2 * (T : ℝ)) := by
      have hz := Real.log_le_log (Real.exp_pos K) (show Real.exp K ≤ 2 * (T : ℝ) by linarith [hn.trans hnT])
      simpa only [Real.log_exp] using hz
    have h1log : 1 ≤ Real.log (2 * (T : ℝ)) := (le_max_left 1 (C/a)).trans hK
    have hz : 0 < Real.log (2 * (T : ℝ)) := by linarith
    have hKsq : K ≤ (Real.log (2 * (T : ℝ)))^2 := by
      nlinarith only [hK, mul_nonneg hz.le (sub_nonneg.mpr h1log)]
    have hCa : C ≤ a * (Real.log (2 * (T : ℝ)))^2 := by
      simpa [mul_comm] using
        (div_le_iff₀ ha).1 ((le_max_right 1 (C/a)).trans hKsq)
    have hDim : C * (T : ℝ)^3 / (Real.log (2 * (T : ℝ)))^2 ≤ d := by
      refine (div_le_iff₀ (by positivity)).2 ?_
      calc
        C * (T : ℝ)^3 ≤ (a * (Real.log (2 * (T : ℝ)))^2) * (T : ℝ)^3 :=
          mul_le_mul_of_nonneg_right hCa (by positivity)
        _ = (a * (T : ℝ)^3) * (Real.log (2 * (T : ℝ)))^2 := by ring
        _ ≤ (d : ℝ) * (Real.log (2 * (T : ℝ)))^2 :=
          mul_le_mul_of_nonneg_right hda (by positivity)
    refine ⟨hlow d T L hd hT ht₀ hL hDim, weakenUpper (mirror_descent_upper d T L hd hT hL) ?_⟩
    have hdp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hcap : (d : ℝ) ≤ (1 + b) * (T : ℝ)^3 :=
      hdb.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hlogd : Real.log (d : ℝ) ≤ Real.log (1 + b) + 3 * Real.log (T : ℝ) := by
      calc
        _ ≤ Real.log ((1 + b) * (T : ℝ)^3) := Real.log_le_log hdp hcap
        _ = _ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
    have hlogb : Real.log (1 + b) ≤ (Real.log (1 + b) / Real.log 2) * Real.log (T : ℝ) := by
      calc
        _ = (Real.log (1 + b) / Real.log 2) * Real.log 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlogT (by positivity)
    have hfactor : Real.log (d : ℝ) ≤ M * Real.log (T : ℝ) := by
      dsimp [M]
      nlinarith only [hlogd, hlogb]
    calc
      _ ≤ L * (M * Real.log (T : ℝ)) / T :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor hL.le) ht.le
      _ = _ := by ring
