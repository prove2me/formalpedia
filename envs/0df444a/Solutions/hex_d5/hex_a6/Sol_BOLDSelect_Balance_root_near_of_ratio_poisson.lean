-- Prove2me | solution 1 for BOLDSelect.Balance.root_near_of_ratio_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:02:19.957104+00:00
-- url     : https://prove2.me/submissions/5cac7307-4e47-4fe5-a70c-844d19104e7a

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

section family

variable {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
  (hFam : ∀ x θ, Fam x θ =
    if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
include hFam

lemma pf_rateI_pos (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    rateI Fam x u θ = ((u * Real.log (u / θ) - u + θ : ℝ) : EReal) := by
  rw [rateI_poisson Fam hFam x u θ hθ, if_pos hu]


lemma pf_rateD (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    rateD Fam x u θ = Real.log (u / θ) := by
  have hloc : (fun v => (rateI Fam x v θ).toReal) =ᶠ[𝓝 u]
      fun v => v * (Real.log v - Real.log θ) - v + θ := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [pf_rateI_pos Fam hFam x v θ hv hθ, EReal.toReal_coe, Real.log_div hv.ne' hθ.ne']
  unfold rateD
  rw [hloc.deriv_eq]
  have hd : HasDerivAt (fun v => v * (Real.log v - Real.log θ) - v + θ)
      (1 * (Real.log u - Real.log θ) + u * u⁻¹ - 1) u := by
    have h1 : HasDerivAt (fun v => Real.log v - Real.log θ) u⁻¹ u :=
      (Real.hasDerivAt_log hu.ne').sub_const _
    exact (((hasDerivAt_id u).mul h1).sub (hasDerivAt_id u)).add_const θ
  rw [hd.deriv, Real.log_div hu.ne' hθ.ne', mul_inv_cancel₀ hu.ne']
  ring


end family

lemma rn_exp_lip (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (C : ℝ) (huC : u ≤ C) (hvC : v ≤ C) :
    |u - v| ≤ C * |Real.log u - Real.log v| := by
  have key : ∀ a b : ℝ, 0 < a → 0 < b → b ≤ a → a - b ≤ a * (Real.log a - Real.log b) := by
    intro a b ha hb hba
    have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h
    have h2 : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h ha.le
    have e : a * (b / a - 1) = b - a := by field_simp
    linarith
  rcases le_total v u with h | h
  · have k := key u v hu hv h
    have hl : Real.log v ≤ Real.log u := Real.log_le_log hv h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    calc u - v ≤ u * (Real.log u - Real.log v) := k
      _ ≤ C * (Real.log u - Real.log v) := mul_le_mul_of_nonneg_right huC (by linarith)
  · have k := key v u hv hu h
    have hl : Real.log u ≤ Real.log v := Real.log_le_log hu h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    calc -(u - v) = v - u := by ring
      _ ≤ v * (Real.log v - Real.log u) := k
      _ ≤ C * (Real.log v - Real.log u) := mul_le_mul_of_nonneg_right hvC (by linarith)
      _ = C * -(Real.log u - Real.log v) := by ring

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hμx : 0 < μx) (hμy : 0 < μy)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, ∀ (A B : ℕ) (u : ℝ), u ∈ uIcc (θ n x) (θ n y) →
      (A : ℝ) * rateD Fam x u (θ n x) + (B : ℝ) * rateD Fam y u (θ n y) = 0 →
      L * A ≤ B → 0 < B → |u - θ n y| ≤ ε := by
  set C : ℝ := μx + μy + 2 with hC
  set D : ℝ := |Real.log μx - Real.log μy| + 1 with hD
  have hC0 : 0 < C := by rw [hC]; linarith
  have hD0 : 0 < D := by rw [hD]; positivity
  refine ⟨C * D / ε, by positivity, ?_⟩
  have hlog : Tendsto (fun n => Real.log (θ n x) - Real.log (θ n y)) atTop
      (𝓝 (Real.log μx - Real.log μy)) :=
    (hθx.log hμx.ne').sub (hθy.log hμy.ne')
  have e1 : ∀ᶠ n in atTop, θ n x ∈ Ioo 0 (μx + 1) := hθx (Ioo_mem_nhds hμx (by linarith))
  have e2 : ∀ᶠ n in atTop, θ n y ∈ Ioo 0 (μy + 1) := hθy (Ioo_mem_nhds hμy (by linarith))
  have e3 : ∀ᶠ n in atTop, Real.log (θ n x) - Real.log (θ n y) ∈
      Ioo (Real.log μx - Real.log μy - 1) (Real.log μx - Real.log μy + 1) :=
    hlog (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [e1, e2, e3] with n h1 h2 h3 A B u hu heq hL hB
  have hupos : 0 < u ∧ u ≤ C := by
    rcases le_total (θ n x) (θ n y) with hle | hle
    · rw [uIcc_of_le hle] at hu
      exact ⟨by linarith [hu.1, h1.1], by rw [hC]; linarith [hu.2, h2.2]⟩
    · rw [uIcc_of_ge hle] at hu
      exact ⟨by linarith [hu.1, h2.1], by rw [hC]; linarith [hu.2, h1.2]⟩
  have hdx : |Real.log (θ n x) - Real.log (θ n y)| ≤ D := by
    rw [hD]
    have := abs_sub_abs_le_abs_sub (Real.log (θ n x) - Real.log (θ n y))
      (Real.log μx - Real.log μy)
    have h4 : |Real.log (θ n x) - Real.log (θ n y) - (Real.log μx - Real.log μy)| < 1 :=
      abs_lt.mpr ⟨by linarith [h3.1], by linarith [h3.2]⟩
    linarith
  rw [pf_rateD Fam hFam x u _ hupos.1 h1.1, pf_rateD Fam hFam y u _ hupos.1 h2.1,
    Real.log_div hupos.1.ne' h1.1.ne', Real.log_div hupos.1.ne' h2.1.ne'] at heq
  set a := |Real.log u - Real.log (θ n y)| with ha
  set d := |Real.log (θ n x) - Real.log (θ n y)| with hd
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hkey : ((A : ℝ) + B) * a = A * d := by
    have e : ((A : ℝ) + B) * (Real.log u - Real.log (θ n y)) =
        A * (Real.log (θ n x) - Real.log (θ n y)) := by linarith
    have := congrArg abs e
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ A + B), abs_of_nonneg hA0] at this
    exact this
  have ha0 : 0 ≤ a := abs_nonneg _
  have hstep : (C * D / ε) * a ≤ D := by
    rcases hA0.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_add] at hkey
      have : a = 0 := by
        have := mul_eq_zero.mp hkey
        rcases this with h | h
        · linarith
        · exact h
      rw [this, mul_zero]; linarith
    · have h5 : (C * D / ε) * A ≤ B := hL
      have h6 : (C * D / ε) * A * a ≤ B * a := mul_le_mul_of_nonneg_right h5 ha0
      have h7 : A * a + B * a = A * d := by linarith
      have h8 : A * ((C * D / ε) * a) ≤ A * D := by
        have : A * d ≤ A * D := mul_le_mul_of_nonneg_left hdx hA0
        nlinarith
      exact le_of_mul_le_mul_left h8 h0
  have hCa : C * a ≤ ε := by
    have h9 : C * a * D ≤ ε * D := by
      have := mul_le_mul_of_nonneg_left hstep hε.le
      rw [show ε * (C * D / ε * a) = C * a * D by field_simp] at this
      linarith
    exact le_of_mul_le_mul_right h9 hD0
  calc |u - θ n y| ≤ C * a := rn_exp_lip u (θ n y) hupos.1 h2.1 C hupos.2
        (by rw [hC]; linarith [h2.2])
    _ ≤ ε := hCa


