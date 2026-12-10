-- Prove2me | solution 1 for Mata2024.Bridges.terminalWidthDerivativeFromL1Gap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:44:23.345506+00:00
-- url     : https://prove2.me/submissions/8db21020-64b5-4189-81d5-3a32a37fb16a

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (w : ℝ→ℝ) (hw : Measurable w) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ x ≥ 0, ∀ y ≥ 0, |w x-w y| ≤ C*|x-y|)
    (B : A→ℝ) (hmB : Measurable B) (hB : ∀ a,0 ≤ B a)
    (s : ℝ→ℝ) (hs : ∀ x ≥ 0, Tendsto (fun ε : ℝ => (w (x+ε)-w x)/ε) (𝓝[>] 0) (𝓝 (s x)))
    (m : A→ℝ) (hm : Measurable m) (hM : ∀ a,m a=0 ∨ m a=1)
    (d : ℝ→A→ℝ) (hmd : ∀ ε > 0,Measurable (d ε))
    (hD : ∀ ε > 0,∀ᵐ a ∂μ,d ε a ∈ Icc (0:ℝ) 1)
    (hL1 : Tendsto (fun ε : ℝ => ∫ a,|d ε a-m a| ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ => ∫ a,(w (B a+ε*d ε a)-w (B a))/ε ∂μ) (𝓝[>] 0)
      (𝓝 (∫ a,m a*s (B a) ∂μ)) := by
  let Q (ε : ℝ) (x : A) := (w (B x+ε*d ε x)-w (B x))/ε
  let G (ε : ℝ) (x : A) := m x*((w (B x+ε)-w (B x))/ε)
  have hmG (ε : ℝ) : Measurable (G ε) :=
    hm.mul (((hw.comp (hmB.add_const ε)).sub (hw.comp hmB)).div_const ε)
  have hmQ (ε : ℝ) (hε : 0<ε) : Measurable (Q ε) :=
    ((hw.comp (hmB.add ((hmd ε hε).const_mul ε))).sub (hw.comp hmB)).div_const ε
  have H (ε : ℝ) (hε : 0 < ε) (x : A) (u v : ℝ)
      (hu : 0 ≤ u) (hv : 0 ≤ v) :
      |(w (B x+ε*u)-w (B x))/ε - (w (B x+ε*v)-w (B x))/ε| ≤ C*|u-v| := by
    have H := hL _ (add_nonneg (hB x) (mul_nonneg hε.le hu))
      _ (add_nonneg (hB x) (mul_nonneg hε.le hv))
    have he : B x+ε*u-(B x+ε*v) = ε*(u-v) := by ring
    rw [← sub_div,abs_div,abs_of_pos hε,
      div_le_iff₀ hε,show w (B x+ε*u)-w (B x)-(w (B x+ε*v)-w (B x))=
        w (B x+ε*u)-w (B x+ε*v) by ring]
    rw [he,abs_mul,abs_of_pos hε] at H
    simpa [mul_assoc,mul_left_comm,mul_comm] using H
  have hIdeal (ε : ℝ) (x : A) : G ε x = (w (B x+ε*m x)-w (B x))/ε := by
    rcases hM x with h|h <;> simp [G,h]
  have hm0 (x : A) : 0 ≤ m x := by rcases hM x with h|h <;> simp [h]
  have hBound (ε : ℝ) (hε : 0 < ε) (x : A) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      ‖(w (B x+ε*u)-w (B x))/ε‖ ≤ C := by
    have h := H ε hε x u 0 hu.1 le_rfl
    simp only [mul_zero,add_zero,sub_self,zero_div,sub_zero,abs_of_nonneg hu.1] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left hu.2 hC)
  have hGI (ε : ℝ) (hε : 0<ε) : Integrable (G ε) μ := Integrable.of_bound
    (hmG ε).aestronglyMeasurable C (ae_of_all _ (fun x => by
      rw [hIdeal]
      exact hBound ε hε x _ ⟨hm0 x,by rcases hM x with h|h <;> simp [h]⟩))
  have hQI (ε : ℝ) (hε : 0<ε) : Integrable (Q ε) μ := Integrable.of_bound
    (hmQ ε hε).aestronglyMeasurable C ((hD ε hε).mono (fun x h => hBound ε hε x _ h))
  have hPos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hGD : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ x ∂μ, ‖G ε x‖ ≤ C := by
    filter_upwards [hPos] with ε he
    exact ae_of_all _ (fun x => by
      rw [hIdeal]
      exact hBound ε he x _ ⟨hm0 x,by rcases hM x with h|h <;> simp [h]⟩)
  have hDCT := tendsto_integral_filter_of_dominated_convergence (F:=G) (f:=fun a => m a*s (B a)) (fun _ : A => C)
    (Eventually.of_forall (fun ε => (hmG ε).aestronglyMeasurable)) hGD
    (integrable_const C)
    (ae_of_all _ fun x => tendsto_const_nhds.mul (hs (B x) (hB x)))
  have hb (ε : ℝ) (hε : 0<ε) :
      |(∫ a,Q ε a ∂μ)-(∫ a,G ε a ∂μ)| ≤ C*(∫ a,|d ε a-m a| ∂μ) := by
    rw [← integral_sub (hQI ε hε) (hGI ε hε),← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae
      ((hQI ε hε).sub (hGI ε hε)).abs ?_ ?_)
    · have hI : Integrable (fun a => |d ε a-m a|) μ :=
        Integrable.of_bound (((hmd ε hε).sub hm).abs).aestronglyMeasurable 1 ((hD ε hε).mono
          (fun x hh => by
            rw [Real.norm_eq_abs,abs_abs,abs_le]
            have H : m x≤1 := by rcases hM x with h|h <;> simp [h]
            constructor <;> linarith [hh.1,hh.2,hm0 x]))
      exact hI.const_mul C
    · filter_upwards [hD ε hε] with x hx
      rw [hIdeal]
      exact H ε hε x _ _ hx.1 (hm0 x)
  have ht : Tendsto (fun ε => C*(∫ a,|d ε a-m a| ∂μ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hL1 : Tendsto _ _ (𝓝 (C*0)))
  have hZ : Tendsto (fun ε => (∫ a,Q ε a ∂μ)-(∫ a,G ε a ∂μ)) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' (hPos.mono (fun ε he => by simpa only [Real.norm_eq_abs] using hb ε he)) ht
  have hFinal := hZ.add hDCT
  simpa only [Real.norm_eq_abs,sub_add_cancel,zero_add] using hFinal
