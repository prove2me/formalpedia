-- Prove2me | solution 1 for KallMayerSLP.SimpleRecourse.lemma_2_16
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:15:14.923452+00:00
-- url     : https://prove2.me/submissions/0aeef364-9e9f-422d-b489-8fb7808129a6

import Mathlib
import Definitions.hex_1c.hex_e8.Def_KallMayerSLP_SimpleRecourse_srt
import Definitions.hex_be.hex_89.Def_KallMayerSLP_SimpleRecourse_expectedSRT
import Theorems.hex_db.hex_e1.Thm_KallMayerSLP_SimpleRecourse_lemma_2_10

open MeasureTheory
set_option autoImplicit false
open MeasureTheory KallMayerSLP.SimpleRecourse

open ProbabilityTheory

private theorem round5_srt_jensen
    (α β γ : ℝ) (hαβ : 0 ≤ α + β) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ : Integrable (fun ξ => ξ) Q) (z : ℝ) :
    srt α β γ z (∫ ξ, ξ ∂Q) ≤ expectedSRT α β γ Q z := by
  have hu : Integrable (fun ξ => ξ - z) Q := hQ.sub (integrable_const z)
  have hp : Integrable (fun ξ => (ξ-z)⁺) Q := hu.pos_part
  have hn : Integrable (fun ξ => (ξ-z)⁻) Q := hu.neg_part
  let A : ℝ := ∫ ξ, (ξ-z)⁺ ∂Q
  let B : ℝ := ∫ ξ, (ξ-z)⁻ ∂Q
  have hA : 0 ≤ A := integral_nonneg (fun ξ => posPart_nonneg _)
  have hB : 0 ≤ B := integral_nonneg (fun ξ => negPart_nonneg _)
  have hmean : (∫ ξ, ξ ∂Q) - z = A - B := by
    calc
      (∫ ξ, ξ ∂Q) - z = ∫ ξ, ξ-z ∂Q := by
        rw [integral_sub hQ (integrable_const z)]
        simp
      _ = ∫ ξ, (ξ-z)⁺ - (ξ-z)⁻ ∂Q := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun ξ => (posPart_sub_negPart (ξ-z)).symm)
      _ = A - B := integral_sub hp hn
  unfold expectedSRT srt
  rw [integral_add (hp.const_mul α) (hn.const_mul β), integral_const_mul, integral_const_mul]
  change α * ((∫ ξ, ξ ∂Q) - z)⁺ + β * ((∫ ξ, ξ ∂Q) - z)⁻ - γ ≤ α*A + β*B - γ
  rw [hmean]
  rcases le_total A B with hAB | hBA
  · have hdiff : A-B ≤ 0 := sub_nonpos.mpr hAB
    have hnegdiff : 0 ≤ -(A-B) := neg_nonneg.mpr hdiff
    simp only [posPart_def, negPart_def, sup_eq_right.mpr hdiff, sup_eq_left.mpr hnegdiff]
    nlinarith [mul_nonneg hαβ hA]
  · have hdiff : 0 ≤ A-B := sub_nonneg.mpr hBA
    have hnegdiff : -(A-B) ≤ 0 := neg_nonpos.mpr hdiff
    simp only [posPart_def, negPart_def, sup_eq_left.mpr hdiff, sup_eq_right.mpr hnegdiff]
    nlinarith [mul_nonneg hαβ hB]

private theorem round5_esrt_eq_integral
    (α β γ : ℝ) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ : Integrable (fun ξ => ξ) Q) (z : ℝ) :
    expectedSRT α β γ Q z = ∫ ξ, srt α β γ z ξ ∂Q := by
  have hu : Integrable (fun ξ => ξ-z) Q := hQ.sub (integrable_const z)
  have hp : Integrable (fun ξ => (ξ-z)⁺) Q := hu.pos_part
  have hn : Integrable (fun ξ => (ξ-z)⁻) Q := hu.neg_part
  unfold expectedSRT srt
  have hnum : Integrable (fun ξ => α * (ξ-z)⁺ + β * (ξ-z)⁻) Q :=
    (hp.const_mul α).add (hn.const_mul β)
  rw [integral_sub hnum (integrable_const γ)]
  simp

private theorem round5_srt_interval (α β γ : ℝ) (hαβ : 0 ≤ α + β) (P : Measure ℝ) [IsProbabilityMeasure P]
    (a b : ℝ) (hae : ∀ᵐ ξ ∂P, ξ ∈ Set.Icc a b) :
    (∀ z : ℝ, z ≤ a ∨ b ≤ z → expectedSRT α β γ P z = srt α β γ z (∫ ξ, ξ ∂P)) ∧
    (∀ z ∈ Set.Ioo a b,
      srt α β γ z (∫ ξ, ξ ∂P) ≤ expectedSRT α β γ P z ∧
        expectedSRT α β γ P z ≤
          (b - ∫ ξ, ξ ∂P) / (b - a) * srt α β γ z a +
            ((∫ ξ, ξ ∂P) - a) / (b - a) * srt α β γ z b) := by
  have hP : Integrable (fun ξ : ℝ => ξ) P := by
    have hi : IntegrableOn (fun ξ : ℝ => ξ) (Set.Icc a b) P :=
      continuous_id.integrableOn_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at hi
  have hmean_a : a ≤ ∫ ξ, ξ ∂P := by
    have h := integral_mono_ae (integrable_const a) hP (hae.mono (fun ξ hξ => hξ.1))
    simpa using h
  have hmean_b : (∫ ξ, ξ ∂P) ≤ b := by
    have h := integral_mono_ae hP (integrable_const b) (hae.mono (fun ξ hξ => hξ.2))
    simpa using h
  have hint (z : ℝ) : Integrable (fun ξ => srt α β γ z ξ) P := by
    have hu : Integrable (fun ξ : ℝ => ξ-z) P := hP.sub' (integrable_const z)
    have hp : Integrable (fun ξ : ℝ => (ξ-z)⁺) P := hu.pos_part
    have hn : Integrable (fun ξ : ℝ => (ξ-z)⁻) P := hu.neg_part
    exact ((hp.const_mul α).add (hn.const_mul β)).sub (integrable_const γ)
  constructor
  · intro z hz
    rw [round5_esrt_eq_integral α β γ P hP z]
    rcases hz with hza | hbz
    · have hlin : (fun ξ => srt α β γ z ξ) =ᵐ[P] (fun ξ => α*(ξ-z)-γ) := by
        filter_upwards [hae] with ξ hξ
        have hnonneg : 0 ≤ ξ-z := sub_nonneg.mpr (hza.trans hξ.1)
        simp only [srt, posPart_def, negPart_def, max_eq_left hnonneg,
          max_eq_right (neg_nonpos.mpr hnonneg), mul_zero, add_zero]
      rw [integral_congr_ae hlin,
        integral_sub ((hP.sub' (integrable_const z)).const_mul α) (integrable_const γ),
        integral_const_mul, integral_sub hP (integrable_const z)]
      have hnonneg : 0 ≤ (∫ ξ, ξ ∂P)-z := sub_nonneg.mpr (hza.trans hmean_a)
      have hm : z ≤ ∫ ξ, ξ ∂P := hza.trans hmean_a
      simp [srt, posPart_def, negPart_def, max_eq_left hnonneg,
        max_eq_right (sub_nonpos.mpr hm)]
    · have hlin : (fun ξ => srt α β γ z ξ) =ᵐ[P] (fun ξ => β*(z-ξ)-γ) := by
        filter_upwards [hae] with ξ hξ
        have hnonpos : ξ-z ≤ 0 := sub_nonpos.mpr (hξ.2.trans hbz)
        have hnonneg' : 0 ≤ z-ξ := sub_nonneg.mpr (hξ.2.trans hbz)
        simp only [srt, posPart_def, negPart_def, neg_sub, max_eq_right hnonpos,
          max_eq_left hnonneg', mul_zero, zero_add]
      have hd : Integrable (fun ξ : ℝ => z-ξ) P := (integrable_const z).sub' hP
      rw [integral_congr_ae hlin, integral_sub (hd.const_mul β) (integrable_const γ),
        integral_const_mul, integral_sub (integrable_const z) hP]
      have hnonpos : (∫ ξ, ξ ∂P)-z ≤ 0 := sub_nonpos.mpr (hmean_b.trans hbz)
      have hm : (∫ ξ, ξ ∂P) ≤ z := hmean_b.trans hbz
      simp [srt, posPart_def, negPart_def, max_eq_right hnonpos,
        max_eq_left (sub_nonneg.mpr hm)]
  · intro z hz
    refine ⟨round5_srt_jensen α β γ hαβ P hP z, ?_⟩
    have hab : 0 < b-a := sub_pos.mpr (hz.1.trans hz.2)
    have hc := (lemma_2_10 α β γ hαβ P hP).1 z
    have hpoint (ξ : ℝ) (hξ : ξ ∈ Set.Icc a b) :
        srt α β γ z ξ ≤ (b-ξ)/(b-a) * srt α β γ z a +
          (ξ-a)/(b-a) * srt α β γ z b := by
      have ha : 0 ≤ (b-ξ)/(b-a) := div_nonneg (sub_nonneg.mpr hξ.2) hab.le
      have hb : 0 ≤ (ξ-a)/(b-a) := div_nonneg (sub_nonneg.mpr hξ.1) hab.le
      have hw : (b-ξ)/(b-a) + (ξ-a)/(b-a) = 1 := by
        field_simp [ne_of_gt hab]
        ring
      have hv : (b-ξ)/(b-a) * a + (ξ-a)/(b-a) * b = ξ := by
        field_simp [ne_of_gt hab]
        ring
      have h := hc.2 (Set.mem_univ a) (Set.mem_univ b) ha hb hw
      simpa only [smul_eq_mul, hv] using h
    have hA : Integrable (fun ξ : ℝ => (b-ξ)/(b-a) * srt α β γ z a) P :=
      (((integrable_const b).sub' hP).div_const (b-a)).mul_const _
    have hB : Integrable (fun ξ : ℝ => (ξ-a)/(b-a) * srt α β γ z b) P :=
      ((hP.sub' (integrable_const a)).div_const (b-a)).mul_const _
    rw [round5_esrt_eq_integral α β γ P hP z]
    calc
      (∫ ξ, srt α β γ z ξ ∂P) ≤
          ∫ ξ, (b-ξ)/(b-a) * srt α β γ z a + (ξ-a)/(b-a) * srt α β γ z b ∂P :=
        integral_mono_ae (hint z) (hA.add hB) (hae.mono (fun ξ hξ => hpoint ξ hξ))
      _ = _ := by
        rw [integral_add hA hB, integral_mul_const, integral_mul_const,
          integral_div, integral_div, integral_sub (integrable_const b) hP,
          integral_sub hP (integrable_const a)]
        simp

private theorem round5_secant_gap
    (α β γ a b z m : ℝ) (hαβ : 0 ≤ α + β) (hab : a < b)
    (hz : z ∈ Set.Icc a b) (hm : m ∈ Set.Icc a b) :
    (b-m)/(b-a) * srt α β γ z a + (m-a)/(b-a) * srt α β γ z b -
      srt α β γ z m ≤ 1/2*(α+β)*((b-a)/2) := by
  have hd : 0 < b-a := sub_pos.mpr hab
  have ha : srt α β γ z a = β*(z-a)-γ := by
    simp [srt, posPart_def, negPart_def, neg_sub,
      max_eq_right (sub_nonpos.mpr hz.1), max_eq_left (sub_nonneg.mpr hz.1)]
  have hb : srt α β γ z b = α*(b-z)-γ := by
    simp [srt, posPart_def, negPart_def, neg_sub,
      max_eq_left (sub_nonneg.mpr hz.2), max_eq_right (sub_nonpos.mpr hz.2)]
  have hquad : (z-a)*(b-z)/(b-a) ≤ (b-a)/4 := by
    apply (div_le_iff₀ hd).2
    nlinarith [sq_nonneg (2*z-a-b)]
  rcases le_total m z with hmz | hzm
  · have hmv : srt α β γ z m = β*(z-m)-γ := by
      simp [srt, posPart_def, negPart_def, neg_sub,
        max_eq_right (sub_nonpos.mpr hmz), max_eq_left (sub_nonneg.mpr hmz)]
    have heq : (b-m)/(b-a) * srt α β γ z a + (m-a)/(b-a) * srt α β γ z b -
        srt α β γ z m = (α+β)*((m-a)*(b-z)/(b-a)) := by
      rw [ha, hb, hmv]
      field_simp [ne_of_gt hd]
      ring
    rw [heq]
    calc
      (α+β)*((m-a)*(b-z)/(b-a)) ≤ (α+β)*((z-a)*(b-z)/(b-a)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (sub_le_sub_right hmz a) (sub_nonneg.mpr hz.2)) hd.le) hαβ
      _ ≤ (α+β)*((b-a)/4) := mul_le_mul_of_nonneg_left hquad hαβ
      _ = 1/2*(α+β)*((b-a)/2) := by ring
  · have hmv : srt α β γ z m = α*(m-z)-γ := by
      simp [srt, posPart_def, negPart_def, neg_sub,
        max_eq_left (sub_nonneg.mpr hzm), max_eq_right (sub_nonpos.mpr hzm)]
    have heq : (b-m)/(b-a) * srt α β γ z a + (m-a)/(b-a) * srt α β γ z b -
        srt α β γ z m = (α+β)*((z-a)*(b-m)/(b-a)) := by
      rw [ha, hb, hmv]
      field_simp [ne_of_gt hd]
      ring
    rw [heq]
    calc
      (α+β)*((z-a)*(b-m)/(b-a)) ≤ (α+β)*((z-a)*(b-z)/(b-a)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sub_le_sub_left hzm b) (sub_nonneg.mpr hz.1)) hd.le) hαβ
      _ ≤ (α+β)*((b-a)/4) := mul_le_mul_of_nonneg_left hquad hαβ
      _ = 1/2*(α+β)*((b-a)/2) := by ring

private theorem round5_interval_error
    (α β γ : ℝ) (hαβ : 0 ≤ α+β) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (a b : ℝ) (hae : ∀ᵐ ξ ∂Q, ξ ∈ Set.Icc a b) (z : ℝ) (hz : z ∈ Set.Ioo a b) :
    0 ≤ expectedSRT α β γ Q z - srt α β γ z (∫ ξ, ξ ∂Q) ∧
    expectedSRT α β γ Q z - srt α β γ z (∫ ξ, ξ ∂Q) ≤ 1/2*(α+β)*((b-a)/2) := by
  have hQ : Integrable (fun ξ : ℝ => ξ) Q := by
    have hi : IntegrableOn (fun ξ : ℝ => ξ) (Set.Icc a b) Q :=
      continuous_id.integrableOn_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at hi
  have hmean_a : a ≤ ∫ ξ, ξ ∂Q := by
    have h := integral_mono_ae (integrable_const a) hQ (hae.mono (fun ξ hξ => hξ.1))
    simpa using h
  have hmean_b : (∫ ξ, ξ ∂Q) ≤ b := by
    have h := integral_mono_ae hQ (integrable_const b) (hae.mono (fun ξ hξ => hξ.2))
    simpa using h
  have hlower := (round5_srt_interval α β γ hαβ Q a b hae).2 z hz
  refine ⟨sub_nonneg.mpr hlower.1, ?_⟩
  exact (sub_le_sub_right hlower.2 _).trans
    (round5_secant_gap α β γ a b z _ hαβ (hz.1.trans hz.2)
      ⟨hz.1.le, hz.2.le⟩ ⟨hmean_a, hmean_b⟩)

private theorem round5_partition_mass
    (P : Measure ℝ) (a₀ a₁ a₂ : ℝ) (h₀₁ : a₀ < a₁) (h₁₂ : a₁ < a₂)
    (hsupp : P.support = Set.Icc a₀ a₂) :
    P (Set.Icc a₀ a₁) ≠ 0 ∧ P (Set.Ioc a₁ a₂) ≠ 0 := by
  have hp₁ : 0 < P (Set.Ioo a₀ a₁) := by
    have hs : (a₀+a₁)/2 ∈ P.support := by
      rw [hsupp]
      constructor <;> linarith
    exact (Measure.mem_support_iff_forall _).1 hs (Set.Ioo a₀ a₁)
      (Ioo_mem_nhds (by linarith) (by linarith))
  have hp₂ : 0 < P (Set.Ioo a₁ a₂) := by
    have hs : (a₁+a₂)/2 ∈ P.support := by
      rw [hsupp]
      constructor <;> linarith
    exact (Measure.mem_support_iff_forall _).1 hs (Set.Ioo a₁ a₂)
      (Ioo_mem_nhds (by linarith) (by linarith))
  exact ⟨ne_of_gt (hp₁.trans_le (measure_mono Set.Ioo_subset_Icc_self)),
    ne_of_gt (hp₂.trans_le (measure_mono Set.Ioo_subset_Ioc_self))⟩


private theorem round5_weighted_cond_integral
    (P : Measure ℝ) [IsFiniteMeasure P] (I : Set ℝ) (hI : P I ≠ 0) (f : ℝ → ℝ) :
    P.real I * (∫ ξ, f ξ ∂P[|I]) = ∫ ξ in I, f ξ ∂P := by
  have hp : (P I).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hI, measure_ne_top P I⟩
  rw [ProbabilityTheory.cond, integral_smul_measure]
  simp only [Measure.real, ENNReal.toReal_inv, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]

private theorem round5_partition_integral
    (P : Measure ℝ) [IsProbabilityMeasure P]
    (a₀ a₁ a₂ : ℝ) (h₀₁ : a₀ < a₁) (h₁₂ : a₁ < a₂)
    (hsupp : P.support = Set.Icc a₀ a₂) (f : ℝ → ℝ) (hf : Integrable f P) :
    P.real (Set.Icc a₀ a₁) * (∫ ξ, f ξ ∂P[|Set.Icc a₀ a₁]) +
      P.real (Set.Ioc a₁ a₂) * (∫ ξ, f ξ ∂P[|Set.Ioc a₁ a₂]) = ∫ ξ, f ξ ∂P := by
  obtain ⟨hp₁, hp₂⟩ := round5_partition_mass P a₀ a₁ a₂ h₀₁ h₁₂ hsupp
  have hd : Disjoint (Set.Icc a₀ a₁) (Set.Ioc a₁ a₂) := by
    apply Set.disjoint_left.mpr
    intro ξ hξ₁ hξ₂
    exact (not_lt_of_ge hξ₁.2) hξ₂.1
  have hae : ∀ᵐ ξ ∂P, ξ ∈ Set.Icc a₀ a₂ := by
    change Set.Icc a₀ a₂ ∈ ae P
    rw [← hsupp]
    exact P.support_mem_ae
  rw [round5_weighted_cond_integral P _ hp₁ f, round5_weighted_cond_integral P _ hp₂ f,
    ← setIntegral_union hd measurableSet_Ioc hf.integrableOn hf.integrableOn,
    Set.Icc_union_Ioc_eq_Icc h₀₁.le h₁₂.le, Measure.restrict_eq_self_of_ae_mem hae]

theorem solution (α β γ : ℝ) (hαβ : 0 ≤ α + β) (P : Measure ℝ) [IsProbabilityMeasure P]
    (a₀ a₁ a₂ : ℝ) (h₀₁ : a₀ < a₁) (h₁₂ : a₁ < a₂) (hsupp : P.support = Set.Icc a₀ a₂) :
    (∀ z ∈ Set.Ioo a₀ a₁,
      0 ≤ expectedSRT α β γ P z -
          (P.real (Set.Icc a₀ a₁) * srt α β γ z (∫ ξ, ξ ∂P[|Set.Icc a₀ a₁]) +
            P.real (Set.Ioc a₁ a₂) * srt α β γ z (∫ ξ, ξ ∂P[|Set.Ioc a₁ a₂])) ∧
      expectedSRT α β γ P z -
          (P.real (Set.Icc a₀ a₁) * srt α β γ z (∫ ξ, ξ ∂P[|Set.Icc a₀ a₁]) +
            P.real (Set.Ioc a₁ a₂) * srt α β γ z (∫ ξ, ξ ∂P[|Set.Ioc a₁ a₂])) ≤
        1 / 2 * P.real (Set.Icc a₀ a₁) * (α + β) * ((a₁ - a₀) / 2)) ∧
    (∀ z ∈ Set.Ioo a₁ a₂,
      0 ≤ expectedSRT α β γ P z -
          (P.real (Set.Icc a₀ a₁) * srt α β γ z (∫ ξ, ξ ∂P[|Set.Icc a₀ a₁]) +
            P.real (Set.Ioc a₁ a₂) * srt α β γ z (∫ ξ, ξ ∂P[|Set.Ioc a₁ a₂])) ∧
      expectedSRT α β γ P z -
          (P.real (Set.Icc a₀ a₁) * srt α β γ z (∫ ξ, ξ ∂P[|Set.Icc a₀ a₁]) +
            P.real (Set.Ioc a₁ a₂) * srt α β γ z (∫ ξ, ξ ∂P[|Set.Ioc a₁ a₂])) ≤
        1 / 2 * P.real (Set.Ioc a₁ a₂) * (α + β) * ((a₂ - a₁) / 2)) ∧
    (∀ z ∈ ({a₀, a₁, a₂} : Set ℝ),
      expectedSRT α β γ P z -
          (P.real (Set.Icc a₀ a₁) * srt α β γ z (∫ ξ, ξ ∂P[|Set.Icc a₀ a₁]) +
            P.real (Set.Ioc a₁ a₂) * srt α β γ z (∫ ξ, ξ ∂P[|Set.Ioc a₁ a₂])) = 0) := by
  obtain ⟨hp₁, hp₂⟩ := round5_partition_mass P a₀ a₁ a₂ h₀₁ h₁₂ hsupp
  letI : IsProbabilityMeasure P[|Set.Icc a₀ a₁] := cond_isProbabilityMeasure hp₁
  letI : IsProbabilityMeasure P[|Set.Ioc a₁ a₂] := cond_isProbabilityMeasure hp₂
  have hae : ∀ᵐ ξ ∂P, ξ ∈ Set.Icc a₀ a₂ := by
    change Set.Icc a₀ a₂ ∈ ae P
    rw [← hsupp]
    exact P.support_mem_ae
  have hae₁ : ∀ᵐ ξ ∂P[|Set.Icc a₀ a₁], ξ ∈ Set.Icc a₀ a₁ := ae_cond_mem measurableSet_Icc
  have hae₂ : ∀ᵐ ξ ∂P[|Set.Ioc a₁ a₂], ξ ∈ Set.Icc a₁ a₂ :=
    (ae_cond_mem measurableSet_Ioc).mono (fun ξ hξ => ⟨hξ.1.le, hξ.2⟩)
  have hP : Integrable (fun ξ : ℝ => ξ) P := by
    have hi : IntegrableOn (fun ξ : ℝ => ξ) (Set.Icc a₀ a₂) P :=
      continuous_id.integrableOn_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at hi
  have hQ₁ : Integrable (fun ξ : ℝ => ξ) P[|Set.Icc a₀ a₁] := by
    have hi : IntegrableOn (fun ξ : ℝ => ξ) (Set.Icc a₀ a₁) P[|Set.Icc a₀ a₁] :=
      continuous_id.integrableOn_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae₁] at hi
  have hQ₂ : Integrable (fun ξ : ℝ => ξ) P[|Set.Ioc a₁ a₂] := by
    have hi : IntegrableOn (fun ξ : ℝ => ξ) (Set.Icc a₁ a₂) P[|Set.Ioc a₁ a₂] :=
      continuous_id.integrableOn_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae₂] at hi
  have hE (z : ℝ) :
      P.real (Set.Icc a₀ a₁) * expectedSRT α β γ P[|Set.Icc a₀ a₁] z +
        P.real (Set.Ioc a₁ a₂) * expectedSRT α β γ P[|Set.Ioc a₁ a₂] z =
          expectedSRT α β γ P z := by
    rw [round5_esrt_eq_integral α β γ _ hQ₁ z, round5_esrt_eq_integral α β γ _ hQ₂ z,
      round5_esrt_eq_integral α β γ P hP z]
    apply round5_partition_integral P a₀ a₁ a₂ h₀₁ h₁₂ hsupp
    have hu : Integrable (fun ξ : ℝ => ξ-z) P := hP.sub (integrable_const z)
    exact ((hu.pos_part.const_mul α).add (hu.neg_part.const_mul β)).sub (integrable_const γ)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have h₂ := (round5_srt_interval α β γ hαβ _ a₁ a₂ hae₂).1 z (Or.inl hz.2.le)
    have herr := round5_interval_error α β γ hαβ _ a₀ a₁ hae₁ z hz
    have heq : expectedSRT α β γ P z -
        (P.real (Set.Icc a₀ a₁) * srt α β γ z (∫ ξ, ξ ∂P[|Set.Icc a₀ a₁]) +
          P.real (Set.Ioc a₁ a₂) * srt α β γ z (∫ ξ, ξ ∂P[|Set.Ioc a₁ a₂])) =
        P.real (Set.Icc a₀ a₁) * (expectedSRT α β γ P[|Set.Icc a₀ a₁] z -
          srt α β γ z (∫ ξ, ξ ∂P[|Set.Icc a₀ a₁])) := by
      rw [← hE z, h₂]
      ring
    rw [heq]
    refine ⟨mul_nonneg measureReal_nonneg herr.1, ?_⟩
    calc
      _ ≤ P.real (Set.Icc a₀ a₁) * (1/2*(α+β)*((a₁-a₀)/2)) :=
        mul_le_mul_of_nonneg_left herr.2 measureReal_nonneg
      _ = _ := by ring
  · intro z hz
    have h₁ := (round5_srt_interval α β γ hαβ _ a₀ a₁ hae₁).1 z (Or.inr hz.1.le)
    have herr := round5_interval_error α β γ hαβ _ a₁ a₂ hae₂ z hz
    have heq : expectedSRT α β γ P z -
        (P.real (Set.Icc a₀ a₁) * srt α β γ z (∫ ξ, ξ ∂P[|Set.Icc a₀ a₁]) +
          P.real (Set.Ioc a₁ a₂) * srt α β γ z (∫ ξ, ξ ∂P[|Set.Ioc a₁ a₂])) =
        P.real (Set.Ioc a₁ a₂) * (expectedSRT α β γ P[|Set.Ioc a₁ a₂] z -
          srt α β γ z (∫ ξ, ξ ∂P[|Set.Ioc a₁ a₂])) := by
      rw [← hE z, h₁]
      ring
    rw [heq]
    refine ⟨mul_nonneg measureReal_nonneg herr.1, ?_⟩
    calc
      _ ≤ P.real (Set.Ioc a₁ a₂) * (1/2*(α+β)*((a₂-a₁)/2)) :=
        mul_le_mul_of_nonneg_left herr.2 measureReal_nonneg
      _ = _ := by ring
  · intro z hz
    have hz₁ : z ≤ a₀ ∨ a₁ ≤ z := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inl le_rfl
      · exact Or.inr le_rfl
      · exact Or.inr h₁₂.le
    have hz₂ : z ≤ a₁ ∨ a₂ ≤ z := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inl h₀₁.le
      · exact Or.inl le_rfl
      · exact Or.inr le_rfl
    have h₁ := (round5_srt_interval α β γ hαβ _ a₀ a₁ hae₁).1 z hz₁
    have h₂ := (round5_srt_interval α β γ hαβ _ a₁ a₂ hae₂).1 z hz₂
    rw [← hE z, h₁, h₂]
    ring

