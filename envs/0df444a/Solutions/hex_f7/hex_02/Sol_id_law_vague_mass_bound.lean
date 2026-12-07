-- Prove2me | solution 1 for id_law_vague_mass_bound
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T11:06:37.541711+00:00
-- url     : https://prove2.me/submissions/f284a3ed-1c67-4e03-95f4-40ddb5637073

import Theorems.hex_f9.hex_21.Thm_id_law_laplace_iteratedConv
import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENNReal.Real

open MeasureTheory MeasureTheory.Measure ENNReal
open scoped NNReal ENNReal

theorem solution (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (μₙ : ℕ → Measure ℝ≥0) (hμ : ∀ n, IsProbabilityMeasure (μₙ n))
    (hroot : ∀ n, 0 < n → μ = (μₙ n).iteratedConv n) :
    ∀ a : ℝ≥0, 0 < a → ∀ b : ℝ≥0, a ≤ b →
      ∃ C : ℝ≥0, ∀ n, (n • μₙ n) (Set.Icc a b) ≤ C := by
  have hf : Measurable
      (fun z : ℝ≥0 => ENNReal.ofReal (Real.exp (-(z : ℝ)))) := by
    measurability
  have hg : Measurable
      (fun z : ℝ≥0 => ENNReal.ofReal (1 - Real.exp (-(z : ℝ)))) := by
    measurability
  have hf_le_one : ∀ z : ℝ≥0,
      ENNReal.ofReal (Real.exp (-(z : ℝ))) ≤ 1 := by
    intro z
    have h : Real.exp (-(z : ℝ)) ≤ 1 := by
      have h2 := Real.exp_monotone (show -(z : ℝ) ≤ 0 by
        exact neg_nonpos.mpr z.2)
      simpa using h2
    calc ENNReal.ofReal (Real.exp (-(z : ℝ)))
        ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal h
      _ = 1 := ENNReal.ofReal_one
  have hf_pos : ∀ z : ℝ≥0, 0 < ENNReal.ofReal (Real.exp (-(z : ℝ))) := by
    intro z
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hL_pos : 0 < ∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂μ := by
    rw [lintegral_pos_iff_support hf]
    have hsup : Function.support
        (fun z : ℝ≥0 => ENNReal.ofReal (Real.exp (-(z : ℝ)))) = Set.univ :=
      Set.eq_univ_of_forall (fun z => (hf_pos z).ne')
    rw [hsup]
    simp
  have hL_le : (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂μ) ≤ 1 := by
    calc (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂μ)
        ≤ ∫⁻ _ : ℝ≥0, (1 : ℝ≥0∞) ∂μ := lintegral_mono (fun z => hf_le_one z)
      _ = μ Set.univ := lintegral_one
      _ = 1 := measure_univ
  have hL_ne_top : (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hL_le
  have hL_toReal_pos :
      0 < (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂μ).toReal :=
    ENNReal.toReal_pos hL_pos.ne' hL_ne_top
  have hL_toReal_le_one :
      (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂μ).toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hL_le
    simpa using h
  have hLn_pos : ∀ n,
      0 < ∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n) := by
    intro n
    haveI := hμ n
    rw [lintegral_pos_iff_support hf]
    have hsup : Function.support
        (fun z : ℝ≥0 => ENNReal.ofReal (Real.exp (-(z : ℝ)))) = Set.univ :=
      Set.eq_univ_of_forall (fun z => (hf_pos z).ne')
    rw [hsup]
    simp
  have hLn_le : ∀ n,
      (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)) ≤ 1 := by
    intro n
    haveI := hμ n
    calc (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n))
        ≤ ∫⁻ _ : ℝ≥0, (1 : ℝ≥0∞) ∂(μₙ n) := lintegral_mono (fun z => hf_le_one z)
      _ = (μₙ n) Set.univ := lintegral_one
      _ = 1 := measure_univ
  have hLn_ne_top : ∀ n,
      (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)) ≠ ⊤ := by
    intro n
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (hLn_le n)
  have hLn_toReal_pos : ∀ n,
      0 < (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)).toReal := by
    intro n
    exact ENNReal.toReal_pos (hLn_pos n).ne' (hLn_ne_top n)
  have hLn_toReal_le_one : ∀ n,
      (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)).toReal ≤ 1 := by
    intro n
    have h := ENNReal.toReal_mono ENNReal.one_ne_top (hLn_le n)
    simpa using h
  have hpow : ∀ n, 0 < n →
      (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂μ)
        = (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)) ^ n := by
    intro n hn
    haveI := hμ n
    have h1 := id_law_laplace_iteratedConv (μₙ n) n 1
    rw [← hroot n hn] at h1
    simpa only [NNReal.coe_one, neg_one_mul] using h1
  have hkey : ∀ n : ℕ, 0 < n → (n : ℝ) *
      (1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)).toReal)
        ≤ -Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂μ).toReal := by
    intro n hn
    have hpowR : ((∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)).toReal) ^ n
        = (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂μ).toReal := by
      rw [← ENNReal.toReal_pow, hpow n hn]
    have hlog : Real.log
        (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)).toReal
        ≤ (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)).toReal - 1 :=
      Real.log_le_sub_one_of_pos (hLn_toReal_pos n)
    have h1 : (n : ℝ) *
        (1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)).toReal)
        ≤ (n : ℝ) * (-Real.log
          (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)).toReal) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
    have h2 : (n : ℝ) * (-Real.log
        (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)).toReal)
        = -Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂μ).toReal := by
      rw [← hpowR, Real.log_pow]
      ring
    linarith [h1, h2]
  have hnsmul : ∀ (n : ℕ) (ν : Measure ℝ≥0) (s : Set ℝ≥0),
      (n • ν) s = (n : ℝ≥0∞) * ν s := by
    intro n ν s
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, Measure.add_apply, ih]
      push_cast
      rw [add_mul, one_mul]
  intro a ha b hab
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hexp : Real.exp (-(a : ℝ)) < 1 := by
    have h := Real.exp_strictMono (show -(a : ℝ) < 0 by linarith)
    simpa using h
  have hc_pos : (0 : ℝ) < 1 - Real.exp (-(a : ℝ)) := by linarith
  have hV_nonneg : (0 : ℝ) ≤
      -Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂μ).toReal := by
    have h := Real.log_nonpos hL_toReal_pos.le hL_toReal_le_one
    linarith
  have hbound : ∀ n, ((n • μₙ n) (Set.Icc a b)).toReal
      ≤ -Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂μ).toReal
        / (1 - Real.exp (-(a : ℝ))) := by
    intro n
    by_cases hn : 0 < n
    · haveI := hμ n
      have hstep1 : (μₙ n) (Set.Icc a b) * ENNReal.ofReal (1 - Real.exp (-(a : ℝ)))
          = ∫⁻ _ in Set.Icc a b, ENNReal.ofReal (1 - Real.exp (-(a : ℝ))) ∂(μₙ n) := by
        rw [setLIntegral_const, mul_comm]
      have hstep2 : (∫⁻ _ in Set.Icc a b, ENNReal.ofReal (1 - Real.exp (-(a : ℝ))) ∂(μₙ n))
          ≤ ∫⁻ z in Set.Icc a b, ENNReal.ofReal (1 - Real.exp (-(z : ℝ))) ∂(μₙ n) := by
        apply setLIntegral_mono hg
        intro x hx
        apply ENNReal.ofReal_le_ofReal
        have hle : Real.exp (-(x : ℝ)) ≤ Real.exp (-(a : ℝ)) :=
          Real.exp_monotone (by
            have hax : (a : ℝ) ≤ (x : ℝ) := NNReal.coe_le_coe.mpr hx.1
            linarith)
        linarith
      have hstep3 : (∫⁻ z in Set.Icc a b, ENNReal.ofReal (1 - Real.exp (-(z : ℝ))) ∂(μₙ n))
          ≤ ∫⁻ z, ENNReal.ofReal (1 - Real.exp (-(z : ℝ))) ∂(μₙ n) :=
        setLIntegral_le_lintegral _ _
      have hstep4 : (∫⁻ z, ENNReal.ofReal (1 - Real.exp (-(z : ℝ))) ∂(μₙ n))
          = 1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)) := by
        have hpt : ∀ z : ℝ≥0, ENNReal.ofReal (1 - Real.exp (-(z : ℝ)))
            = 1 - ENNReal.ofReal (Real.exp (-(z : ℝ))) := by
          intro z
          rw [ENNReal.ofReal_sub 1 (Real.exp_nonneg _), ENNReal.ofReal_one]
        calc (∫⁻ z, ENNReal.ofReal (1 - Real.exp (-(z : ℝ))) ∂(μₙ n))
            = ∫⁻ z, (1 - ENNReal.ofReal (Real.exp (-(z : ℝ)))) ∂(μₙ n) :=
              lintegral_congr hpt
          _ = (∫⁻ _ : ℝ≥0, (1 : ℝ≥0∞) ∂(μₙ n))
              - (∫⁻ z, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)) :=
              lintegral_sub hf (hLn_ne_top n) (ae_of_all _ (fun z => hf_le_one z))
          _ = 1 - (∫⁻ z, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)) := by
              rw [lintegral_one, measure_univ]
      have hI : (μₙ n) (Set.Icc a b) * ENNReal.ofReal (1 - Real.exp (-(a : ℝ)))
          ≤ 1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)) := by
        rw [hstep1]
        exact hstep2.trans (hstep3.trans hstep4.le)
      have hI' : (μₙ n) (Set.Icc a b) * ENNReal.ofReal (1 - Real.exp (-(a : ℝ)))
          ≤ ENNReal.ofReal
            (1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)).toReal) := by
        have hsub : ENNReal.ofReal
            (1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)).toReal)
            = 1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)) := by
          rw [ENNReal.ofReal_sub 1 (ENNReal.toReal_nonneg), ENNReal.ofReal_one,
            ENNReal.ofReal_toReal (hLn_ne_top n)]
        rw [hsub]
        exact hI
      have hI_R : ((μₙ n) (Set.Icc a b)).toReal * (1 - Real.exp (-(a : ℝ)))
          ≤ 1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)).toReal := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI'
        rw [ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 - Real.exp (-(a : ℝ))),
          ENNReal.toReal_ofReal (by
            have hle1 := hLn_toReal_le_one n
            linarith : (0 : ℝ) ≤
              1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)).toReal)] at h
        exact h
      have hX : ((μₙ n) (Set.Icc a b)).toReal
          ≤ (1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)).toReal)
            / (1 - Real.exp (-(a : ℝ))) := by
        rw [le_div_iff₀ hc_pos]
        exact hI_R
      rw [hnsmul n (μₙ n) (Set.Icc a b), ENNReal.toReal_mul, ENNReal.toReal_natCast]
      calc (n : ℝ) * ((μₙ n) (Set.Icc a b)).toReal
          ≤ (n : ℝ) * ((1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)).toReal)
              / (1 - Real.exp (-(a : ℝ)))) :=
            mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg n)
        _ = ((n : ℝ) * (1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂(μₙ n)).toReal))
            / (1 - Real.exp (-(a : ℝ))) := (mul_div_assoc _ _ _).symm
        _ ≤ (-Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂μ).toReal)
            / (1 - Real.exp (-(a : ℝ))) :=
            (div_le_div_iff_of_pos_right hc_pos).mpr (hkey n hn)
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst hn0
      have h0 : ((0 • μₙ 0) (Set.Icc a b)).toReal = 0 := by simp
      rw [h0]
      exact div_nonneg hV_nonneg hc_pos.le
  have hne : ∀ n, (n • μₙ n) (Set.Icc a b) ≠ ⊤ := by
    intro n
    have h1 : (n • μₙ n) (Set.Icc a b) ≤ (n : ℝ≥0∞) := by
      rw [hnsmul n (μₙ n) (Set.Icc a b)]
      have hle : (μₙ n) (Set.Icc a b) ≤ 1 := by
        haveI := hμ n
        calc (μₙ n) (Set.Icc a b) ≤ (μₙ n) Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      calc (n : ℝ≥0∞) * (μₙ n) (Set.Icc a b) ≤ (n : ℝ≥0∞) * 1 :=
            mul_le_mul_of_nonneg_left hle zero_le
        _ = (n : ℝ≥0∞) := mul_one _
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) h1
  set C : ℝ≥0 := ⟨-Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂μ).toReal
      / (1 - Real.exp (-(a : ℝ))), div_nonneg hV_nonneg hc_pos.le⟩ with hC
  refine ⟨C, fun n => ?_⟩
  have hC_eq : (C : ℝ) = -Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(z : ℝ))) ∂μ).toReal
      / (1 - Real.exp (-(a : ℝ))) := rfl
  rw [← ENNReal.ofReal_coe_nnreal, hC_eq]
  exact (ENNReal.le_ofReal_iff_toReal_le (hne n)
    (div_nonneg hV_nonneg hc_pos.le)).mpr (hbound n)
