-- Prove2me | solution 1 for Auto.thetaTOffcenter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:08:49.262132+00:00
-- url     : https://prove2.me/submissions/15e4342d-c27f-429f-b1e0-894ccf387974

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_34.hex_be.Thm_Auto_thetaTOffcenter_bracket_pos
public import Theorems.hex_42.hex_db.Thm_Auto_thetaTOffcenter_bracket_sq_le_three_halves
public import Theorems.hex_da.hex_ca.Thm_Auto_thetaTOffcenter_large
public import Theorems.hex_3d.hex_80.Thm_Auto_thetaTOffcenter_lead
public import Theorems.hex_7d.hex_e8.Thm_Auto_thetaTOffcenter_rpow_three
public import Theorems.hex_29.hex_bb.Thm_Auto_thetaTOffcenter_one_small
public import Theorems.hex_bb.hex_5a.Thm_Auto_thetaTOffcenter_two_small

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (k : ℤ) (hk : k ≤ -1) (v₀ v₁ : ℝ) :
    Real.rpow 2 ((k : ℝ) / 2) *
        ∫ t : ℝ in Set.Icc 1 2,
          bracketBump (v₀ - t * ((2 : ℝ) ^ (-k))) ^ 2 *
            bracketBump (v₁ - t * ((2 : ℝ) ^ (-k))) ^ 2 ≤
      C_thetaTOffcenter *
        (Real.rpow (bracketBump v₀) (3 / 2 : ℝ) *
            Real.rpow (bracketBump v₁) (3 / 2 : ℝ) +
          Real.rpow (bracketBump (v₀ + v₁)) (3 / 2 : ℝ) *
            Real.rpow (bracketBump (v₀ - v₁)) (3 / 2 : ℝ)) := by
  rw [C_thetaTOffcenter]
  let R : ℝ := (2 : ℝ) ^ (-k)
  have hR : 0 < R := by
    dsimp [R]
    exact zpow_pos (by norm_num) _
  have hRtwo : 2 ≤ R := by
    dsimp [R]
    calc
      2 = (2 : ℝ) ^ (1 : ℤ) := by norm_num
      _ ≤ (2 : ℝ) ^ (-k) := by
        apply zpow_le_zpow_right₀ (by norm_num)
        omega
  have hlead : Real.rpow 2 ((k : ℝ) / 2) =
      Real.rpow R (-(1 / 2 : ℝ)) := by
    simpa only [R] using thetaTOffcenter_lead k
  have hA : 0 ≤ Real.rpow (bracketBump v₀) (3 / 2 : ℝ) *
      Real.rpow (bracketBump v₁) (3 / 2 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (thetaTOffcenter_bracket_pos v₀).le _)
      (Real.rpow_nonneg (thetaTOffcenter_bracket_pos v₁).le _)
  have hC : 0 ≤ Real.rpow (bracketBump (v₀ + v₁)) (3 / 2 : ℝ) *
      Real.rpow (bracketBump (v₀ - v₁)) (3 / 2 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (thetaTOffcenter_bracket_pos (v₀ + v₁)).le _)
      (Real.rpow_nonneg (thetaTOffcenter_bracket_pos (v₀ - v₁)).le _)
  change Real.rpow 2 ((k : ℝ) / 2) *
      ∫ t : ℝ in Set.Icc 1 2,
        bracketBump (v₀ - t * R) ^ 2 * bracketBump (v₁ - t * R) ^ 2 ≤ _
  rw [hlead]
  by_cases h₀ : 3 * R ≤ |v₀|
  · by_cases h₁ : 3 * R ≤ |v₁|
    · have hpoint (t : ℝ) (ht : t ∈ Set.Icc 1 2) :
          bracketBump (v₀ - t * R) ^ 2 * bracketBump (v₁ - t * R) ^ 2 ≤
            54 * (Real.rpow (bracketBump v₀) (3 / 2 : ℝ) *
              Real.rpow (bracketBump v₁) (3 / 2 : ℝ)) := by
        have hlarge₀ := thetaTOffcenter_large R v₀ t hR h₀ ht
        have hlarge₁ := thetaTOffcenter_large R v₁ t hR h₁ ht
        have hp₀ : Real.rpow (bracketBump (v₀ - t * R)) (3 / 2 : ℝ) ≤
            Real.rpow (3 * bracketBump v₀) (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (thetaTOffcenter_bracket_pos _).le hlarge₀ (by norm_num)
        have hp₁ : bracketBump (v₁ - t * R) ^ 2 ≤
            9 * Real.rpow (bracketBump v₁) (3 / 2 : ℝ) := by
          calc
            bracketBump (v₁ - t * R) ^ 2 ≤ (3 * bracketBump v₁) ^ 2 := by
              exact pow_le_pow_left₀ (thetaTOffcenter_bracket_pos _).le hlarge₁ 2
            _ = 9 * bracketBump v₁ ^ 2 := by ring
            _ ≤ 9 * Real.rpow (bracketBump v₁) (3 / 2 : ℝ) := by
              gcongr
              exact thetaTOffcenter_bracket_sq_le_three_halves v₁
        calc
          bracketBump (v₀ - t * R) ^ 2 * bracketBump (v₁ - t * R) ^ 2 ≤
              Real.rpow (bracketBump (v₀ - t * R)) (3 / 2 : ℝ) *
                bracketBump (v₁ - t * R) ^ 2 := by
            gcongr
            exact thetaTOffcenter_bracket_sq_le_three_halves _
          _ ≤ Real.rpow (3 * bracketBump v₀) (3 / 2 : ℝ) *
                (9 * Real.rpow (bracketBump v₁) (3 / 2 : ℝ)) := by
            exact mul_le_mul hp₀ hp₁ (sq_nonneg _) (Real.rpow_nonneg
              (mul_nonneg (by norm_num) (thetaTOffcenter_bracket_pos v₀).le) _)
          _ = (9 * Real.rpow 3 (3 / 2 : ℝ)) *
              (Real.rpow (bracketBump v₀) (3 / 2 : ℝ) *
                Real.rpow (bracketBump v₁) (3 / 2 : ℝ)) := by
            have hmul : Real.rpow (3 * bracketBump v₀) (3 / 2 : ℝ) =
                Real.rpow 3 (3 / 2 : ℝ) *
                  Real.rpow (bracketBump v₀) (3 / 2 : ℝ) :=
              Real.mul_rpow (by norm_num) (thetaTOffcenter_bracket_pos v₀).le
            rw [hmul]
            ring
          _ ≤ 54 * (Real.rpow (bracketBump v₀) (3 / 2 : ℝ) *
                Real.rpow (bracketBump v₁) (3 / 2 : ℝ)) := by
            gcongr
            nlinarith [thetaTOffcenter_rpow_three]
      have hint : ∫ t : ℝ in Set.Icc 1 2,
          bracketBump (v₀ - t * R) ^ 2 * bracketBump (v₁ - t * R) ^ 2 ≤
          54 * (Real.rpow (bracketBump v₀) (3 / 2 : ℝ) *
            Real.rpow (bracketBump v₁) (3 / 2 : ℝ)) := by
        calc
          ∫ t : ℝ in Set.Icc 1 2,
              bracketBump (v₀ - t * R) ^ 2 * bracketBump (v₁ - t * R) ^ 2 ≤
              ∫ _t : ℝ in Set.Icc 1 2,
                54 * (Real.rpow (bracketBump v₀) (3 / 2 : ℝ) *
                  Real.rpow (bracketBump v₁) (3 / 2 : ℝ)) := by
            apply MeasureTheory.setIntegral_mono_of_nonneg
            · exact fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
            · exact fun t ht ↦ hpoint t ht
            · exact integrableOn_const (measure_Icc_lt_top.ne)
          _ = 54 * (Real.rpow (bracketBump v₀) (3 / 2 : ℝ) *
                Real.rpow (bracketBump v₁) (3 / 2 : ℝ)) := by
            norm_num [MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le]
      have hhalf : Real.rpow R (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      calc
        Real.rpow R (-(1 / 2 : ℝ)) *
            ∫ t : ℝ in Set.Icc 1 2,
              bracketBump (v₀ - t * R) ^ 2 * bracketBump (v₁ - t * R) ^ 2 ≤
            Real.rpow R (-(1 / 2 : ℝ)) *
              (54 * (Real.rpow (bracketBump v₀) (3 / 2 : ℝ) *
                Real.rpow (bracketBump v₁) (3 / 2 : ℝ))) := by
              exact mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg hR.le _)
        _ ≤ 1 * (54 * (Real.rpow (bracketBump v₀) (3 / 2 : ℝ) *
                Real.rpow (bracketBump v₁) (3 / 2 : ℝ))) := by
              gcongr
        _ ≤ 133 *
            (Real.rpow (bracketBump v₀) (3 / 2 : ℝ) *
                Real.rpow (bracketBump v₁) (3 / 2 : ℝ) +
              Real.rpow (bracketBump (v₀ + v₁)) (3 / 2 : ℝ) *
                Real.rpow (bracketBump (v₀ - v₁)) (3 / 2 : ℝ)) := by
          nlinarith
    · have hsmall := thetaTOffcenter_one_small R v₁ v₀ hR hRtwo h₁ h₀
      calc
        Real.rpow R (-(1 / 2 : ℝ)) *
            ∫ t : ℝ in Set.Icc 1 2,
              bracketBump (v₀ - t * R) ^ 2 * bracketBump (v₁ - t * R) ^ 2 =
            Real.rpow R (-(1 / 2 : ℝ)) *
              ∫ t : ℝ in Set.Icc 1 2,
                bracketBump (v₁ - t * R) ^ 2 * bracketBump (v₀ - t * R) ^ 2 := by
              congr 1
              apply integral_congr_ae
              filter_upwards [] with t
              ring
        _ ≤ 126 * (Real.rpow (bracketBump v₁) (3 / 2 : ℝ) *
              Real.rpow (bracketBump v₀) (3 / 2 : ℝ)) := hsmall
        _ ≤ 133 *
            (Real.rpow (bracketBump v₀) (3 / 2 : ℝ) *
                Real.rpow (bracketBump v₁) (3 / 2 : ℝ) +
              Real.rpow (bracketBump (v₀ + v₁)) (3 / 2 : ℝ) *
                Real.rpow (bracketBump (v₀ - v₁)) (3 / 2 : ℝ)) := by
          nlinarith
  · by_cases h₁ : 3 * R ≤ |v₁|
    · have hsmall := thetaTOffcenter_one_small R v₀ v₁ hR hRtwo h₀ h₁
      calc
        Real.rpow R (-(1 / 2 : ℝ)) *
            ∫ t : ℝ in Set.Icc 1 2,
              bracketBump (v₀ - t * R) ^ 2 * bracketBump (v₁ - t * R) ^ 2 ≤
            126 * (Real.rpow (bracketBump v₀) (3 / 2 : ℝ) *
              Real.rpow (bracketBump v₁) (3 / 2 : ℝ)) := hsmall
        _ ≤ 133 *
            (Real.rpow (bracketBump v₀) (3 / 2 : ℝ) *
                Real.rpow (bracketBump v₁) (3 / 2 : ℝ) +
              Real.rpow (bracketBump (v₀ + v₁)) (3 / 2 : ℝ) *
                Real.rpow (bracketBump (v₀ - v₁)) (3 / 2 : ℝ)) := by
          nlinarith
    · have hsmall := thetaTOffcenter_two_small R v₀ v₁ hR hRtwo h₀ h₁
      calc
        Real.rpow R (-(1 / 2 : ℝ)) *
            ∫ t : ℝ in Set.Icc 1 2,
              bracketBump (v₀ - t * R) ^ 2 * bracketBump (v₁ - t * R) ^ 2 ≤
            133 * (Real.rpow (bracketBump (v₀ + v₁)) (3 / 2 : ℝ) *
              Real.rpow (bracketBump (v₀ - v₁)) (3 / 2 : ℝ)) := hsmall
        _ ≤ 133 *
            (Real.rpow (bracketBump v₀) (3 / 2 : ℝ) *
                Real.rpow (bracketBump v₁) (3 / 2 : ℝ) +
              Real.rpow (bracketBump (v₀ + v₁)) (3 / 2 : ℝ) *
                Real.rpow (bracketBump (v₀ - v₁)) (3 / 2 : ℝ)) := by
          nlinarith
end Auto
