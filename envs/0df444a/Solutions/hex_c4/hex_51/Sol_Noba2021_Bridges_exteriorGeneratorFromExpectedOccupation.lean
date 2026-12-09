-- Prove2me | solution 1 for Noba2021.Bridges.exteriorGeneratorFromExpectedOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:14:13.825452+00:00
-- url     : https://prove2.me/submissions/c481eff2-e1ce-45ef-b3e0-8ae1004a4a64

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (g : ℝ → ℝ) (a : ℝ) (ha : 0≤a) (hm : Measurable g)
    (hC : ConcaveOn ℝ (Ici a) g) (hGa : 0≤g a)
    (hZero : ∀ x∈Ico (0:ℝ) a,g x=0)
    (κ : ℝ → Measure ℝ)
    (hSupp : ∀ b>a, κ b (Icc 0 b)ᶜ=0)
    (hMass : ∀ b>a, 0<κ b (Icc ((a+b)/2) b))
    (hI : ∀ b>a, Integrable g (κ b))
    (h : ∀ b>a, (∫ y,g y ∂κ b)≤0) :
    ∀ x≥a,g x≤0 := by
  have H (b : ℝ) (hb : a<b) : g b≤0 := by
    by_contra! hgb
    have H (y : ℝ) (hy : y∈Icc a b) : (y-a)/(b-a)*g b≤g y := by
      let l := (b-y)/(b-a)
      let r := (y-a)/(b-a)
      have hd : 0<b-a := sub_pos.mpr hb
      have hl : 0≤l := div_nonneg (sub_nonneg.mpr hy.2) hd.le
      have hr : 0≤r := div_nonneg (sub_nonneg.mpr hy.1) hd.le
      have hs : l+r=1 := by dsimp [l,r]; field_simp [hd.ne'] <;> ring
      have he : l*a+r*b=y := by dsimp [l,r]; field_simp [hd.ne'] <;> ring
      have hh := hC.2 (mem_Ici.mpr (le_refl a)) (mem_Ici.mpr hb.le) hl hr hs
      change l*g a+r*g b≤g (l*a+r*b) at hh
      rw [he] at hh
      exact (le_add_of_nonneg_left (mul_nonneg hl hGa)).trans hh
    have hna : 0≤ᵐ[κ b] g := by
      have he : ∀ᵐ y ∂κ b,y∈Icc 0 b := ae_iff.mpr (hSupp b hb)
      filter_upwards [he] with y hy
      rcases lt_or_ge y a with hy'|hy'
      · rw [hZero y ⟨hy.1,hy'⟩]; exact le_rfl
      · exact (mul_nonneg (div_nonneg (sub_nonneg.mpr hy') (sub_pos.mpr hb).le) hgb.le).trans (H y ⟨hy',hy.2⟩)
    have hSub : Icc ((a+b)/2) b ⊆ Function.support g := by
      intro y hy
      have hY : a<y := (show a<(a+b)/2 by linarith).trans_le hy.1
      have hn : 0<(y-a)/(b-a)*g b := mul_pos
        (div_pos (sub_pos.mpr hY) (sub_pos.mpr hb)) hgb
      exact (hn.trans_le (H y ⟨hY.le,hy.2⟩)).ne'
    have hPos := (integral_pos_iff_support_of_nonneg_ae hna (hI b hb)).mpr
      ((hMass b hb).trans_le (measure_mono hSub))
    linarith [h b hb]
  intro x hx
  rcases hx.eq_or_lt with hEq|hlt
  · subst x
    by_contra! h
    let η := min (g a) 1
    have hη : 0<η := lt_min h zero_lt_one
    let y := a+1
    let t := η/(2*(|g y|+g a+1))
    have ht : 0<t := by unfold t; positivity
    have ht₁ : t≤1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      unfold η
      linarith [min_le_left (g a) (1:ℝ),abs_nonneg (g y)]
    have hy : a<y := by unfold y; linarith
    have hh := hC.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy.le)
      (sub_nonneg.mpr ht₁) ht.le (sub_add_cancel 1 t)
    have h1 : a<(1-t)*a+t*y := by nlinarith
    have h2 := H _ h1
    have hDen : 0<2*(|g y|+g a+1) := by positivity
    have hProd : t*(|g y|+g a+1)=η/2 := by unfold t; field_simp [hDen.ne'] <;> ring
    have hLow : 0<(1-t)*g a+t*g y := by
      have hG := mul_le_mul_of_nonneg_left (neg_abs_le (g y)) ht.le
      have hE : η≤g a := min_le_left ..
      nlinarith
    exact h2.not_gt (hLow.trans_le hh)
  · exact H x hlt
