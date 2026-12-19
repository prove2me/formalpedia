-- Prove2me | solution 1 for PriorAgnosticAgg.integral_integral_le_of_two_point
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:39:49.141473+00:00
-- url     : https://prove2.me/submissions/905bbd9e-b6ec-4b84-9a29-c46f9eae72c5

import Mathlib

namespace PriorAgnosticAgg
open MeasureTheory Set

theorem affine_majorant (k : ℝ → ℝ) (lam c : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (hc : ∀ α ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, α * a + (1 - α) * b = lam →
      α * k a + (1 - α) * k b ≤ c) :
    ∃ s : ℝ, ∀ p ∈ Icc (0:ℝ) 1, k p ≤ c + s * (p - lam) := by
  have hlam : k lam ≤ c := by
    have := hc 1 ⟨zero_le_one, le_rfl⟩ lam ⟨h0.le, h1.le⟩ lam ⟨h0.le, h1.le⟩ (by ring)
    linarith
  -- key chord inequality
  have key : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, a < lam → lam < b →
      (k b - c) / (b - lam) ≤ (c - k a) / (lam - a) := by
    intro a ha b hb hal hlb
    have hba : 0 < b - a := by linarith
    set α := (b - lam) / (b - a) with hα
    have hα0 : 0 ≤ α := div_nonneg (by linarith) hba.le
    have hα1 : α ≤ 1 := by rw [hα, div_le_one hba]; linarith
    have hmix : α * a + (1 - α) * b = lam := by
      rw [hα]; field_simp; ring
    have := hc α ⟨hα0, hα1⟩ a ha b hb hmix
    have h1' : 1 - α = (lam - a) / (b - a) := by rw [hα]; field_simp; ring
    rw [h1', hα] at this
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have e : (b - lam) / (b - a) * k a + (lam - a) / (b - a) * k b
        = ((b - lam) * k a + (lam - a) * k b) / (b - a) := by field_simp
    rw [e, div_le_iff₀ hba] at this
    nlinarith
  set T := (fun b => (k b - c) / (b - lam)) '' Ioc lam 1 with hT
  have hne : T.Nonempty := ⟨_, mem_image_of_mem _ (show (1:ℝ) ∈ Ioc lam 1 from ⟨h1, le_rfl⟩)⟩
  have hbdd : BddAbove T := by
    refine ⟨(c - k 0) / (lam - 0), ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact key 0 ⟨le_rfl, zero_le_one⟩ b ⟨by linarith [hb.1], hb.2⟩ h0 hb.1
  refine ⟨sSup T, fun p hp => ?_⟩
  rcases lt_trichotomy p lam with hpl | rfl | hpl
  · have hs : sSup T ≤ (c - k p) / (lam - p) := by
      refine csSup_le hne ?_
      rintro _ ⟨b, hb, rfl⟩
      exact key p hp b ⟨by linarith [hb.1], hb.2⟩ hpl hb.1
    rw [le_div_iff₀ (by linarith)] at hs
    nlinarith
  · simpa using hlam
  · have hs : (k p - c) / (p - lam) ≤ sSup T :=
      le_csSup hbdd (mem_image_of_mem _ ⟨hpl, hp.2⟩)
    rw [div_le_iff₀ (by linarith)] at hs
    nlinarith

theorem integrable_id_of_mem_Icc (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : ∀ᵐ p ∂P, p ∈ Icc (0:ℝ) 1) : Integrable (fun p : ℝ => p) P :=
  Integrable.of_bound aestronglyMeasurable_id 1 (by
    filter_upwards [hP] with p hp
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hp.1, hp.2])

/-- 1D two-point reduction: `∫ k dP ≤ c` for every probability measure on `[0,1]` with mean `lam`. -/
theorem integral_le_of_two_point (k : ℝ → ℝ) (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : ∀ᵐ p ∂P, p ∈ Icc (0:ℝ) 1) (lam c : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (hmean : ∫ p, p ∂P = lam) (hk : Integrable k P)
    (hc : ∀ α ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, α * a + (1 - α) * b = lam →
      α * k a + (1 - α) * k b ≤ c) :
    ∫ p, k p ∂P ≤ c := by
  obtain ⟨s, hs⟩ := affine_majorant k lam c h0 h1 hc
  have hid := integrable_id_of_mem_Icc P hP
  calc ∫ p, k p ∂P ≤ ∫ p, (c + s * (p - lam)) ∂P := by
        refine integral_mono_ae hk ((integrable_const c).add ((hid.sub (integrable_const lam)).const_mul s)) ?_
        filter_upwards [hP] with p hp using hs p hp
    _ = c := by
        have hi : Integrable (fun p : ℝ => s * (p - lam)) P := (hid.sub (integrable_const lam)).const_mul s
        rw [integral_add (integrable_const c) hi, integral_const_mul,
          integral_sub hid (integrable_const lam), hmean]
        simp

/-- 2D two-point reduction for an iterated integral. -/
theorem integral_integral_le_of_two_point (K : ℝ → ℝ → ℝ) (hK : Measurable (Function.uncurry K))
    (M : ℝ) (hM : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, |K a b| ≤ M)
    (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : ∀ᵐ p ∂P₁, p ∈ Icc (0:ℝ) 1) (hP₂ : ∀ᵐ p ∂P₂, p ∈ Icc (0:ℝ) 1) (lam c : ℝ)
    (h0 : 0 < lam) (h1 : lam < 1) (hm₁ : ∫ p, p ∂P₁ = lam) (hm₂ : ∫ p, p ∂P₂ = lam)
    (hc : ∀ α₁ ∈ Icc (0:ℝ) 1, ∀ a₁ ∈ Icc (0:ℝ) 1, ∀ b₁ ∈ Icc (0:ℝ) 1,
      ∀ α₂ ∈ Icc (0:ℝ) 1, ∀ a₂ ∈ Icc (0:ℝ) 1, ∀ b₂ ∈ Icc (0:ℝ) 1,
      α₁ * a₁ + (1 - α₁) * b₁ = lam → α₂ * a₂ + (1 - α₂) * b₂ = lam →
      α₁ * (α₂ * K a₁ a₂ + (1 - α₂) * K a₁ b₂) + (1 - α₁) * (α₂ * K b₁ a₂ + (1 - α₂) * K b₁ b₂)
        ≤ c) :
    ∫ p, ∫ q, K p q ∂P₂ ∂P₁ ≤ c := by
  have hsec : ∀ a, Measurable (fun q => K a q) := fun a =>
    hK.comp (measurable_const.prodMk measurable_id)
  have hsecInt : ∀ a ∈ Icc (0:ℝ) 1, Integrable (fun q => K a q) P₂ := fun a ha =>
    Integrable.of_bound (hsec a).aestronglyMeasurable M (by
      filter_upwards [hP₂] with q hq; rw [Real.norm_eq_abs]; exact hM a ha q hq)
  have hk₁m : Measurable (fun p => ∫ q, K p q ∂P₂) :=
    (hK.stronglyMeasurable.integral_prod_right' (ν := P₂)).measurable
  have hk₁b : ∀ p ∈ Icc (0:ℝ) 1, |∫ q, K p q ∂P₂| ≤ M := by
    intro p hp
    have := norm_integral_le_of_norm_le_const (μ := P₂) (f := fun q => K p q) (C := M) (by
      filter_upwards [hP₂] with q hq; rw [Real.norm_eq_abs]; exact hM p hp q hq)
    simpa [Real.norm_eq_abs] using this
  have hk₁ : Integrable (fun p => ∫ q, K p q ∂P₂) P₁ :=
    Integrable.of_bound hk₁m.aestronglyMeasurable M (by
      filter_upwards [hP₁] with p hp; rw [Real.norm_eq_abs]; exact hk₁b p hp)
  refine integral_le_of_two_point _ P₁ hP₁ lam c h0 h1 hm₁ hk₁ ?_
  intro α₁ hα₁ a₁ ha₁ b₁ hb₁ hmix₁
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hsecInt a₁ ha₁).const_mul _) ((hsecInt b₁ hb₁).const_mul _)]
  refine integral_le_of_two_point _ P₂ hP₂ lam c h0 h1 hm₂
    (((hsecInt a₁ ha₁).const_mul _).add ((hsecInt b₁ hb₁).const_mul _)) ?_
  intro α₂ hα₂ a₂ ha₂ b₂ hb₂ hmix₂
  have := hc α₁ hα₁ a₁ ha₁ b₁ hb₁ α₂ hα₂ a₂ ha₂ b₂ hb₂ hmix₁ hmix₂
  linarith



end PriorAgnosticAgg

open PriorAgnosticAgg MeasureTheory Set in
theorem solution (K : ℝ → ℝ → ℝ) (hK : Measurable (Function.uncurry K))
    (M : ℝ) (hM : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, |K a b| ≤ M)
    (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : ∀ᵐ p ∂P₁, p ∈ Icc (0:ℝ) 1) (hP₂ : ∀ᵐ p ∂P₂, p ∈ Icc (0:ℝ) 1) (lam c : ℝ)
    (h0 : 0 < lam) (h1 : lam < 1) (hm₁ : ∫ p, p ∂P₁ = lam) (hm₂ : ∫ p, p ∂P₂ = lam)
    (hc : ∀ α₁ ∈ Icc (0:ℝ) 1, ∀ a₁ ∈ Icc (0:ℝ) 1, ∀ b₁ ∈ Icc (0:ℝ) 1,
      ∀ α₂ ∈ Icc (0:ℝ) 1, ∀ a₂ ∈ Icc (0:ℝ) 1, ∀ b₂ ∈ Icc (0:ℝ) 1,
      α₁ * a₁ + (1 - α₁) * b₁ = lam → α₂ * a₂ + (1 - α₂) * b₂ = lam →
      α₁ * (α₂ * K a₁ a₂ + (1 - α₂) * K a₁ b₂) + (1 - α₁) * (α₂ * K b₁ a₂ + (1 - α₂) * K b₁ b₂)
        ≤ c) :
    ∫ p, ∫ q, K p q ∂P₂ ∂P₁ ≤ c :=
  integral_integral_le_of_two_point K hK M hM P₁ P₂ hP₁ hP₂ lam c h0 h1 hm₁ hm₂ hc
