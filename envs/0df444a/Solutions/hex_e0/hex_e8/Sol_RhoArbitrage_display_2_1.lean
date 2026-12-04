-- Prove2me | solution 1 for RhoArbitrage.display_2_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T15:14:37.886316+00:00
-- url     : https://prove2.me/submissions/06513e4e-053a-4c29-a819-e6e5bca55f01

import Mathlib
import Definitions.hex_e7.hex_66.Def_RhoArbitrage_IsRieszL
import Definitions.hex_83.hex_14.Def_RhoArbitrage_IsRiskFunctional
import Definitions.hex_99.hex_65.Def_RhoArbitrage_rhoInf

open MeasureTheory Filter Topology RhoArbitrage

private lemma ereal_coe_mul_le_mul_left {a : ℝ} (ha : 0 ≤ a) {x y : EReal} (hxy : x ≤ y) :
    (a : EReal) * x ≤ (a : EReal) * y :=
  mul_le_mul_of_nonneg_left hxy (EReal.coe_nonneg.mpr ha)

private lemma ereal_inv_mul_cancel_left {a : ℝ} (ha : a ≠ 0) (x : EReal) :
    ((a⁻¹ : ℝ) : EReal) * ((a : EReal) * x) = x := by
  rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ha, EReal.coe_one, one_mul]

private lemma ereal_mul_inv_cancel_left {a : ℝ} (ha : a ≠ 0) (x : EReal) :
    (a : EReal) * (((a⁻¹ : ℝ) : EReal) * x) = x := by
  rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ha, EReal.coe_one, one_mul]

private lemma scaled_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {ρ : (Ω → ℝ) → EReal}
    (hρ : IsRiskFunctional P L ρ) {X : Ω → ℝ} (hX : X ∈ L)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ((s⁻¹ : ℝ) : EReal) * ρ (s • X) ≤ ((t⁻¹ : ℝ) : EReal) * ρ (t • X) := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hlam : 1 ≤ t / s := (one_le_div hs).mpr hst
  have hstar := hρ.star_shaped (s • X) (hL.smul_mem s X hX) (t / s) hlam
  have hsmul : (t / s) • (s • X) = t • X := by
    rw [smul_smul, div_mul_cancel₀ t hs.ne']
  rw [hsmul] at hstar
  have hmul := ereal_coe_mul_le_mul_left (inv_nonneg.mpr ht.le) hstar
  calc
    ((s⁻¹ : ℝ) : EReal) * ρ (s • X)
        = (((t⁻¹ * (t / s) : ℝ) : EReal)) * ρ (s • X) := by
          congr 2
          field_simp [hs.ne', ht.ne']
    _ = ((t⁻¹ : ℝ) : EReal) * (((t / s : ℝ) : EReal) * ρ (s • X)) := by
          rw [EReal.coe_mul, mul_assoc]
    _ ≤ ((t⁻¹ : ℝ) : EReal) * ρ (t • X) := hmul

private lemma scaled_le_rhoInf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {ρ : (Ω → ℝ) → EReal}
    (hρ : IsRiskFunctional P L ρ) {X : Ω → ℝ} (hX : X ∈ L) {s : ℝ} (hs : 0 < s) :
    ((s⁻¹ : ℝ) : EReal) * ρ (s • X) ≤ rhoInf ρ X := by
  let t : ℝ := max s 1
  have hst : s ≤ t := le_max_left s 1
  have ht1 : 1 ≤ t := le_max_right s 1
  calc
    ((s⁻¹ : ℝ) : EReal) * ρ (s • X)
        ≤ ((t⁻¹ : ℝ) : EReal) * ρ (t • X) := scaled_mono hL hρ hX hs hst
    _ ≤ rhoInf ρ X := le_iSup₂_of_le t ht1 le_rfl

private lemma rhoInf_smul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {ρ : (Ω → ℝ) → EReal}
    (hρ : IsRiskFunctional P L ρ) {X : Ω → ℝ} (hX : X ∈ L) {lam : ℝ} (hlam : 0 < lam) :
    rhoInf ρ (lam • X) ≤ (lam : EReal) * rhoInf ρ X := by
  unfold rhoInf
  refine iSup₂_le ?_
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have htl : 0 < t * lam := mul_pos ht0 hlam
  have h1 : ((t⁻¹ : ℝ) : EReal) * ρ (t • (lam • X)) =
      (lam : EReal) * ((((t * lam)⁻¹ : ℝ) : EReal) * ρ ((t * lam) • X)) := by
    rw [smul_smul, ← mul_assoc, ← EReal.coe_mul]
    congr 2
    field_simp [ht0.ne', hlam.ne']
  rw [h1]
  exact ereal_coe_mul_le_mul_left hlam.le (scaled_le_rhoInf hL hρ hX htl)

private lemma rhoInf_smul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Set (Ω → ℝ)} (hL : IsRieszL P L) {ρ : (Ω → ℝ) → EReal}
    (hρ : IsRiskFunctional P L ρ) {X : Ω → ℝ} (hX : X ∈ L) {lam : ℝ} (hlam : 0 < lam) :
    rhoInf ρ (lam • X) = (lam : EReal) * rhoInf ρ X := by
  apply le_antisymm (rhoInf_smul_le hL hρ hX hlam)
  have hinv := rhoInf_smul_le hL hρ (hL.smul_mem lam X hX) (inv_pos.mpr hlam)
  rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul] at hinv
  have hmul := ereal_coe_mul_le_mul_left hlam.le hinv
  rwa [ereal_mul_inv_cancel_left hlam.ne'] at hmul

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L : Set (Ω → ℝ)) (hL : IsRieszL P L) (ρ : (Ω → ℝ) → EReal) (hρ : IsRiskFunctional P L ρ) :
    (∀ X ∈ L, Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : EReal) * ρ (t • X)) atTop (𝓝 (rhoInf ρ X))) ∧
    IsRiskFunctional P L (rhoInf ρ) ∧
    (∀ X ∈ L, ∀ lam : ℝ, 0 < lam → rhoInf ρ (lam • X) = (lam : EReal) * rhoInf ρ X) ∧
    (∀ X ∈ L, ρ X ≤ rhoInf ρ X) ∧
    (∀ η : (Ω → ℝ) → EReal,
      (∀ X ∈ L, ∀ lam : ℝ, 0 < lam → η (lam • X) = (lam : EReal) * η X) →
      (∀ X ∈ L, ρ X ≤ η X) → ∀ X ∈ L, rhoInf ρ X ≤ η X) := by
  have hle : ∀ X ∈ L, ρ X ≤ rhoInf ρ X := by
    intro X hX
    have h1 := scaled_le_rhoInf hL hρ hX zero_lt_one
    simpa only [inv_one, EReal.coe_one, one_mul, one_smul] using h1
  have hpos : ∀ X ∈ L, ∀ lam : ℝ, 0 < lam → rhoInf ρ (lam • X) = (lam : EReal) * rhoInf ρ X :=
    fun X hX lam hlam => rhoInf_smul hL hρ hX hlam
  refine ⟨?_, ?_, hpos, hle, ?_⟩
  · intro X hX
    rw [tendsto_order]
    refine ⟨?_, ?_⟩
    · intro a ha
      unfold rhoInf at ha
      rcases lt_iSup_iff.mp ha with ⟨t₀, ha⟩
      rcases lt_iSup_iff.mp ha with ⟨ht₀, ha⟩
      filter_upwards [eventually_ge_atTop t₀] with t ht
      exact lt_of_lt_of_le ha (scaled_mono hL hρ hX (lt_of_lt_of_le zero_lt_one ht₀) ht)
    · intro b hb
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact lt_of_le_of_lt (scaled_le_rhoInf hL hρ hX (lt_of_lt_of_le zero_lt_one ht)) hb
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro X hX hbot
      have h1 := hle X hX
      rw [hbot] at h1
      exact hρ.ne_bot X hX (le_bot_iff.mp h1)
    · intro X₁ hX₁ X₂ hX₂ hle_ae
      unfold rhoInf
      refine iSup₂_le ?_
      intro t ht
      have ht0 : 0 ≤ t := le_trans zero_le_one ht
      have hsmul_ae : t • X₁ ≤ᵐ[P] t • X₂ := by
        filter_upwards [hle_ae] with ω hω
        exact mul_le_mul_of_nonneg_left hω ht0
      have hmono := hρ.monotone (t • X₁) (hL.smul_mem t X₁ hX₁) (t • X₂) (hL.smul_mem t X₂ hX₂) hsmul_ae
      exact le_iSup₂_of_le t ht (ereal_coe_mul_le_mul_left (inv_nonneg.mpr ht0) hmono)
    · apply le_antisymm
      · unfold rhoInf
        refine iSup₂_le ?_
        intro t _
        rw [smul_zero, hρ.normalised, mul_zero]
      · have h0 := hle 0 hL.zero_mem
        rwa [hρ.normalised] at h0
    · intro X hX lam hlam
      rw [hpos X hX lam (lt_of_lt_of_le zero_lt_one hlam)]
  · intro η hη_pos hη_ge X hX
    unfold rhoInf
    refine iSup₂_le ?_
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    calc
      ((t⁻¹ : ℝ) : EReal) * ρ (t • X)
          ≤ ((t⁻¹ : ℝ) : EReal) * η (t • X) :=
            ereal_coe_mul_le_mul_left (inv_nonneg.mpr ht0.le) (hη_ge (t • X) (hL.smul_mem t X hX))
      _ = ((t⁻¹ : ℝ) : EReal) * ((t : EReal) * η X) := by
            rw [hη_pos X hX t ht0]
      _ = η X := ereal_inv_mul_cancel_left ht0.ne' (η X)
