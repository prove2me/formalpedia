-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.solves_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:08:13.586699+00:00
-- url     : https://prove2.me/submissions/54e2576d-d035-4724-8b19-521b32cf6972

import Theorems.hex_ec.hex_c2.Thm_PeskirShiryaev_AmericanPut_early_exercise_premium
import Theorems.hex_ff.hex_3f.Thm_PeskirShiryaev_AmericanPut_stopping_structure
import Theorems.hex_a7.hex_e0.Thm_PeskirShiryaev_AmericanPut_value_basic
import Theorems.hex_1f.hex_a6.Thm_PeskirShiryaev_AmericanPut_U_eq_kernels

open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut
open scoped NNReal ENNReal

lemma solvesB_integral_exp (r h : ℝ) (hr : 0 < r) :
    ∫ u in (0:ℝ)..h, Real.exp (-r * u) = (1 - Real.exp (-r * h)) / r := by
  have hd : ∀ u ∈ Set.uIcc (0:ℝ) h,
      HasDerivAt (fun u => -Real.exp (-r * u) / r) (Real.exp (-r * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun u => -r * u) (-r) u := by
      simpa using (hasDerivAt_id u).const_mul (-r)
    have h2 := (h1.exp).neg.div_const r
    have e : -(Real.exp (-r * u) * -r) / r = Real.exp (-r * u) := by
      field_simp
    rw [e] at h2
    exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp
  field_simp
  ring

lemma solvesB_tcdf_zero {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (u y : ℝ) (hy : 0 ≤ y) :
    M.transitionCDF u 0 y = 1 := by
  unfold Model.transitionCDF
  split_ifs <;> simp_all

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) :
    M.Solves M.boundary := by
  obtain ⟨hmono, hbT, hb01, hstop, _⟩ := stopping_structure M
  obtain ⟨hVG, hVK, hVT, -, -, -, -, -⟩ := value_basic M
  intro t ht
  have hbnn : 0 ≤ M.boundary t := by
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h, hbT]; exact M.K_pos.le
    · exact (hb01 t ⟨ht.1, h⟩).1
  have hbK : M.boundary t ≤ M.K := by
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h, hbT]
    · exact (hb01 t ⟨ht.1, h⟩).2.le
  rcases eq_or_lt_of_le hbnn with h0 | hpos
  · -- boundary zero: direct computation
    rw [← h0]
    unfold Model.european Model.premium
    have e1 : ∫ z in (0:ℝ)..M.K, M.transitionCDF (M.T - t) 0 (M.K - z) = M.K := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ))]
      · simp
      · intro z hz
        rw [Set.uIcc_of_le M.K_pos.le] at hz
        exact solvesB_tcdf_zero M _ _ (by linarith [hz.2])
    have e2 : ∫ u in (0:ℝ)..(M.T - t), Real.exp (-M.r * u) *
        M.transitionCDF u 0 (M.boundary (t + u)) = ∫ u in (0:ℝ)..(M.T - t), Real.exp (-M.r * u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by linarith [ht.2])] at hu
      simp only
      rw [solvesB_tcdf_zero M _ _ (by rw [h0]; exact hmono (by linarith [hu.1])), mul_one]
    rw [e1, e2, solvesB_integral_exp _ _ M.r_pos]
    have := M.r_pos.ne'
    field_simp
    ring
  · have hV : M.value t (M.boundary t) = M.payoff (M.boundary t) := by
      rcases eq_or_lt_of_le ht.2 with h | h
      · exact hVT t _ h.ge hpos
      · exact (hstop t ⟨ht.1, h⟩ _ hpos).2 le_rfl
    have hP := early_exercise_premium M t (M.boundary t) ht hpos
    have hU : M.value t (M.boundary t) = M.U M.boundary t (M.boundary t) := hP
    rw [← U_eq_kernels M M.boundary t _ ht.2 hbnn, ← hU, hV]
    unfold Model.payoff
    rw [max_eq_left (by linarith)]
