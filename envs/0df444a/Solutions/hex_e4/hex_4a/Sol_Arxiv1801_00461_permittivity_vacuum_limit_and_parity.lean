-- Prove2me | solution 1 for Arxiv1801_00461.permittivity_vacuum_limit_and_parity
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T21:59:57.816161+00:00
-- url     : https://prove2.me/submissions/06f047f3-5732-4deb-8f17-6eb46766ddba

import Mathlib
import Definitions.hex_02.hex_70.Def_Arxiv1801_00461_Basic

open MeasureTheory Filter Topology Arxiv1801_00461

private lemma tendsto_causalFT_atTop (g : ℝ → ℝ) :
    Tendsto (fun ω : ℝ => causalFT g ω) atTop (𝓝 0) := by
  let f : ℝ → ℂ := (Set.Ioi (0 : ℝ)).indicator (fun τ => (g τ : ℂ))
  have hrl : Tendsto (fun w : ℝ => ∫ τ : ℝ, Real.fourierChar (-(τ * w)) • f τ)
      (cocompact ℝ) (𝓝 0) :=
    Real.tendsto_integral_exp_smul_cocompact f
  have hle_cocompact : (atTop : Filter ℝ) ≤ cocompact ℝ := by
    intro s hs
    rcases Filter.mem_cocompact.mp hs with ⟨K, hK, hKs⟩
    rcases hK.bddAbove with ⟨R, hR⟩
    filter_upwards [Filter.eventually_gt_atTop R] with x hx
    exact hKs fun hxK => not_lt_of_ge (hR hxK) hx
  have hscale : Tendsto (fun ω : ℝ => ω / (2 * Real.pi)) atTop (cocompact ℝ) :=
    (Filter.Tendsto.atTop_div_const (by positivity) tendsto_id).mono_right hle_cocompact
  have hcomp := hrl.comp hscale
  refine hcomp.congr fun ω => ?_
  dsimp only [Function.comp_apply, causalFT, f]
  rw [← integral_indicator measurableSet_Ioi]
  congr 1 with τ
  by_cases hτ : τ ∈ Set.Ioi (0 : ℝ)
  · simp only [Set.indicator_of_mem hτ]
    rw [Circle.smul_def, Real.fourierChar_apply]
    have harg : (↑(2 * Real.pi * -(τ * (ω / (2 * Real.pi)))) : ℂ) * Complex.I =
        -(Complex.I * (ω : ℂ) * (τ : ℂ)) := by
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hr : 2 * Real.pi * -(τ * (ω / (2 * Real.pi))) = -(ω * τ) := by
        field_simp [hpi]
      rw [hr]
      push_cast
      ring
    rw [harg, smul_eq_mul, mul_comm]
  · simp [Set.indicator_of_notMem hτ]

private lemma causalFT_neg_real (g : ℝ → ℝ) (ω : ℝ) :
    causalFT g ((-ω : ℝ) : ℂ) = starRingEnd ℂ (causalFT g ω) := by
  unfold causalFT
  rw [← integral_conj]
  congr 1 with τ
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]

theorem solution (eps0 : ℝ) (heps0 : 0 < eps0) (chi : ℝ → ℝ)
    (hchi : IntegrableOn chi (Set.Ioi 0)) :
    (∀ ω : ℝ, permittivity eps0 chi ω - eps0 = permDev eps0 chi ω) ∧
    Tendsto (fun ω : ℝ => permDev eps0 chi ω) atTop (𝓝 0) ∧
    Tendsto (fun ω : ℝ => permittivity eps0 chi ω) atTop (𝓝 (eps0 : ℂ)) ∧
    (∀ ω : ℝ, (permDev eps0 chi ((-ω : ℝ) : ℂ)).re = (permDev eps0 chi ω).re) ∧
    (∀ ω : ℝ, (permDev eps0 chi ((-ω : ℝ) : ℂ)).im = -(permDev eps0 chi ω).im) := by
  have hpart1 : ∀ ω : ℝ, permittivity eps0 chi ω - eps0 = permDev eps0 chi ω := by
    intro ω
    unfold permittivity permDev causalFT
    have hmul : (eps0 : ℂ) * ∫ τ in Set.Ioi (0 : ℝ), (chi τ : ℂ) * Complex.exp (-(Complex.I * ω * τ)) =
        ∫ τ in Set.Ioi (0 : ℝ), ((eps0 * chi τ : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω * τ)) := by
      rw [← integral_const_mul]
      congr 1 with τ
      push_cast
      ring
    rw [mul_add, mul_one, add_sub_cancel_left, hmul]
  have hpart2 : Tendsto (fun ω : ℝ => permDev eps0 chi ω) atTop (𝓝 0) :=
    tendsto_causalFT_atTop (fun τ => eps0 * chi τ)
  refine ⟨hpart1, hpart2, ?_, ?_, ?_⟩
  · have hlim : Tendsto (fun ω : ℝ => permDev eps0 chi ω + (eps0 : ℂ)) atTop (𝓝 (0 + (eps0 : ℂ))) :=
      hpart2.add tendsto_const_nhds
    rw [zero_add] at hlim
    refine hlim.congr fun ω => ?_
    rw [← hpart1 ω]
    ring
  · intro ω
    have h := causalFT_neg_real (fun τ => eps0 * chi τ) ω
    change (permDev eps0 chi ((-ω : ℝ) : ℂ)).re = (permDev eps0 chi ω).re
    unfold permDev
    rw [h, Complex.conj_re]
  · intro ω
    have h := causalFT_neg_real (fun τ => eps0 * chi τ) ω
    change (permDev eps0 chi ((-ω : ℝ) : ℂ)).im = -(permDev eps0 chi ω).im
    unfold permDev
    rw [h, Complex.conj_im]
