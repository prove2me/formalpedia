-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.cl_hockey_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:55:59.068284+00:00
-- url     : https://prove2.me/submissions/e64d3eee-d44c-48e3-9d21-cd97b30052df

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Theorems.hex_03.hex_20.Thm_Formalism_MainNotions_ColumnSystems_Pf_cl_sd_ratio_le
import Theorems.hex_ab.hex_03.Thm_Formalism_MainNotions_ColumnSystems_Pf_cl_hockey
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (m B : ℕ) (La : ℝ) (hm : 4 ≤ m) (hB : m + 1 ≤ B) (hLa0 : 0 ≤ La) (hLa : 4 * La ≤ (m : ℝ) + 1) :
    (1 - Real.exp (-La / 3)) * (sd m B : ℝ) ≤
      ((∑ jp ∈ range (⌊La * (B : ℝ) / ((m : ℝ) + 1)⌋₊ + 1), sdXi m (B - jp) : ℕ) : ℝ) := by
  set J := ⌊La * (B : ℝ) / ((m : ℝ) + 1)⌋₊ with hJ
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hBr : (m : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hB
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
  have hx0 : 0 ≤ La * (B : ℝ) / ((m : ℝ) + 1) := div_nonneg (mul_nonneg hLa0 hB0) hm1.le
  have hxB : La * (B : ℝ) / ((m : ℝ) + 1) ≤ (B : ℝ) / 4 := by
    rw [div_le_iff₀ hm1]
    nlinarith
  have hJle : (J : ℝ) ≤ La * (B : ℝ) / ((m : ℝ) + 1) := Nat.floor_le hx0
  have hJlt : La * (B : ℝ) / ((m : ℝ) + 1) < (J : ℝ) + 1 := Nat.lt_floor_add_one _
  have hJB : J + 1 ≤ B := by
    have : (J : ℝ) + 1 ≤ B := by linarith
    exact_mod_cast this
  have hhock := cl_hockey m B (J + 1) (by omega) hJB
  have hBm : (0 : ℝ) < (B : ℝ) + m := by positivity
  have hcastBL : ((B - (J + 1) : ℕ) : ℝ) = (B : ℝ) - ((J : ℝ) + 1) := by
    rw [Nat.cast_sub hJB]; push_cast; ring
  set θ : ℝ := 1 - ((J : ℝ) + 1) / ((B : ℝ) + m) with hθ
  have hLB : (J : ℝ) + 1 ≤ (B : ℝ) + m := by
    have : ((J + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hJB
    push_cast at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  have hθ0 : 0 ≤ θ := by
    rw [hθ, sub_nonneg, div_le_iff₀ hBm]; linarith
  have hratio : (sd m (B - (J + 1)) : ℝ) ≤ θ ^ m * (sd m B : ℝ) := by
    apply cl_sd_ratio_le _ _ θ hθ0 m
    intro t _ htm
    rw [hcastBL]
    have htm' : (t : ℝ) ≤ m := by exact_mod_cast htm
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have e : θ * ((B : ℝ) + t) = ((B : ℝ) + t) - ((J : ℝ) + 1) * ((B : ℝ) + t) / ((B : ℝ) + m) := by
      rw [hθ]; ring
    have hJ0 : (0 : ℝ) ≤ (J : ℝ) + 1 := by positivity
    have : ((J : ℝ) + 1) * ((B : ℝ) + t) / ((B : ℝ) + m) ≤ (J : ℝ) + 1 := by
      rw [div_le_iff₀ hBm]; nlinarith
    rw [e]; linarith
  have hθexp : θ ^ m ≤ Real.exp (-La / 3) := by
    have h1 : θ ≤ Real.exp (-(((J : ℝ) + 1) / ((B : ℝ) + m))) := by
      have := Real.add_one_le_exp (-(((J : ℝ) + 1) / ((B : ℝ) + m)))
      rw [hθ]; linarith
    have h2 : θ ^ m ≤ Real.exp (-(((J : ℝ) + 1) / ((B : ℝ) + m))) ^ m := pow_le_pow_left₀ hθ0 h1 m
    rw [← Real.exp_nat_mul] at h2
    refine h2.trans (Real.exp_le_exp.mpr ?_)
    have hLa' : La * (B : ℝ) < ((J : ℝ) + 1) * ((m : ℝ) + 1) := (div_lt_iff₀ hm1).mp hJlt
    have hq : ((m : ℝ) + 1) * ((B : ℝ) + m) ≤ 3 * m * B := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hBr) (by linarith : (0 : ℝ) ≤ 2 * m - 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ m + 1) (by linarith : (0 : ℝ) ≤ m - 1)]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have key : La * ((B : ℝ) + m) * ((m : ℝ) + 1) ≤ 3 * m * ((J : ℝ) + 1) * ((m : ℝ) + 1) := by
      calc La * ((B : ℝ) + m) * ((m : ℝ) + 1) = La * (((m : ℝ) + 1) * ((B : ℝ) + m)) := by ring
        _ ≤ La * (3 * m * B) := mul_le_mul_of_nonneg_left hq hLa0
        _ = 3 * m * (La * B) := by ring
        _ ≤ 3 * m * (((J : ℝ) + 1) * ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hLa'.le (by positivity)
        _ = 3 * m * ((J : ℝ) + 1) * ((m : ℝ) + 1) := by ring
    have key2 : La * ((B : ℝ) + m) ≤ 3 * m * ((J : ℝ) + 1) := le_of_mul_le_mul_right key hm1
    have e : (m : ℝ) * -(((J : ℝ) + 1) / ((B : ℝ) + m)) = -((m * ((J : ℝ) + 1)) / ((B : ℝ) + m)) := by ring
    rw [e]
    have : La / 3 ≤ (m * ((J : ℝ) + 1)) / ((B : ℝ) + m) := by
      rw [le_div_iff₀ hBm]; linarith
    linarith
  have hsd0 : (0 : ℝ) ≤ (sd m B : ℝ) := Nat.cast_nonneg _
  have hc := congrArg (Nat.cast (R := ℝ)) hhock
  push_cast at hc ⊢
  nlinarith [mul_le_mul_of_nonneg_right hθexp hsd0, hratio, hc]
end Formalism.MainNotions.ColumnSystems.Pf
