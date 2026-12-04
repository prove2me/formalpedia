-- Prove2me | solution 1 for PolarizedLearning.limit_bias
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T22:42:22.413456+00:00
-- url     : https://prove2.me/submissions/65b23ea8-bad1-4723-967b-299a8d886cfe

import Mathlib
import Definitions.hex_c0.hex_7a.Def_PolarizedLearning_Model

open MeasureTheory

namespace PolarizedLearning

lemma g_bounds {a π : ℝ} (ha0 : 1 / 2 < a) (ha1 : a < 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (Q : Quality) :
    0 ≤ g a π Q ∧ g a π Q ≤ 1 ∧ (π < 1 → g a π Q < 1) ∧ (0 < π → 0 < g a π Q) := by
  cases Q <;> simp only [g]
  · have hd : 0 < π * a + (1 - π) * (1 - a) := by nlinarith
    refine ⟨by positivity, ?_, fun h => ?_, fun h => by positivity⟩
    · rw [div_le_one hd]; nlinarith
    · rw [div_lt_one hd]; nlinarith
  · have hd : 0 < π * (1 - a) + (1 - π) * a := by nlinarith
    refine ⟨div_nonneg (by nlinarith) hd.le, ?_, fun h => ?_, fun h => div_pos (by nlinarith) hd⟩
    · rw [div_le_one hd]; nlinarith
    · rw [div_lt_one hd]; nlinarith

lemma f_bounds {a π : ℝ} (ha0 : 1 / 2 < a) (ha1 : a < 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (Q : Quality) :
    0 ≤ f a π Q ∧ f a π Q ≤ 1 ∧ (π < 1 → f a π Q < 1) ∧ (0 < π → 0 < f a π Q) := by
  obtain ⟨h1, h2, h3, h4⟩ := g_bounds ha0 ha1 hπ0 hπ1 .high
  obtain ⟨l1, l2, l3, l4⟩ := g_bounds ha0 ha1 hπ0 hπ1 .low
  cases Q <;> simp only [f]
  · exact ⟨by nlinarith, by nlinarith, fun h => by nlinarith [h3 h, l3 h],
      fun h => by nlinarith [h4 h, l4 h]⟩
  · exact ⟨by nlinarith, by nlinarith, fun h => by nlinarith [h3 h, l3 h],
      fun h => by nlinarith [h4 h, l4 h]⟩

lemma f_measurable (a : ℝ) (Q : Quality) : Measurable (fun π => f a π Q) := by
  cases Q <;> simp only [f, g] <;> fun_prop

lemma f_integrable {ν : Measure ℝ} [IsProbabilityMeasure ν] {a : ℝ} (ha0 : 1 / 2 < a) (ha1 : a < 1)
    (hI : ν (Set.Icc 0 1)ᶜ = 0) (Q : Quality) : Integrable (fun π => f a π Q) ν := by
  have hae : ∀ᵐ π ∂ν, π ∈ Set.Icc (0 : ℝ) 1 := measure_eq_zero_iff_ae_notMem.mp hI |>.mono
    (fun π h => by simpa using h)
  refine Integrable.mono' (integrable_const (1 : ℝ)) (f_measurable a Q).aestronglyMeasurable ?_
  exact hae.mono fun π h => by
    have := f_bounds ha0 ha1 h.1 h.2 Q
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, this.2.1⟩

lemma integral_pos_of {ν : Measure ℝ} [IsProbabilityMeasure ν] {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hI : ν (Set.Icc 0 1)ᶜ = 0) (h0 : ∀ π ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ π ∧ φ π ≤ 1)
    {T : Set ℝ} (hT : ∀ π ∈ T ∩ Set.Icc 0 1, 0 < φ π) (hTpos : 0 < ν (T ∩ Set.Icc 0 1)) :
    0 < ∫ π, φ π ∂ν := by
  have hae : ∀ᵐ π ∂ν, π ∈ Set.Icc (0 : ℝ) 1 := measure_eq_zero_iff_ae_notMem.mp hI |>.mono
    (fun π h => by simpa using h)
  have hnn : 0 ≤ᵐ[ν] φ := hae.mono fun π h => (h0 π h).1
  have hint : Integrable φ ν := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hφ.aestronglyMeasurable ?_
    exact hae.mono fun π h => by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(h0 π h).1], (h0 π h).2⟩
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
  refine lt_of_lt_of_le hTpos (measure_mono fun π hπ => ?_)
  exact (hT π hπ).ne'

end PolarizedLearning

open PolarizedLearning in
theorem solution (P : Params) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hsupp : ν (Pi P x) = 1)
    (hA1 : piMinus P x < piPlus P x → 0 < ν (Set.Ioo (piMinus P x) (piPlus P x))) :
    (piMinus P x < 1 → P.L + (P.H - P.L) * ∫ π, f P.al π .high ∂ν < P.H) ∧
    (0 < piPlus P x → P.L < P.L + (P.H - P.L) * ∫ π, f P.al π .low ∂ν) := by
  have hsub : Pi P x ⊆ Set.Icc 0 1 := by
    rintro _ ⟨b, hb, rfl⟩
    exact hb.1.1
  have hne : (Pi P x).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; rintro h; rw [h] at hsupp; simp at hsupp
  have hbb : BddBelow (Pi P x) := ⟨0, fun _ h => (hsub h).1⟩
  have hba : BddAbove (Pi P x) := ⟨1, fun _ h => (hsub h).2⟩
  have hm0 : 0 ≤ piMinus P x := le_csInf hne fun _ h => (hsub h).1
  have hp1 : piPlus P x ≤ 1 := csSup_le hne fun _ h => (hsub h).2
  have hmp : piMinus P x ≤ piPlus P x := by
    obtain ⟨y, hy⟩ := hne
    exact (csInf_le hbb hy).trans (le_csSup hba hy)
  have hS : Pi P x ⊆ Set.Icc (piMinus P x) (piPlus P x) :=
    fun _ h => ⟨csInf_le hbb h, le_csSup hba h⟩
  have hSfull : ν (Set.Icc (piMinus P x) (piPlus P x)) = 1 :=
    le_antisymm prob_le_one (hsupp ▸ measure_mono hS)
  have hSc : ν (Set.Icc (piMinus P x) (piPlus P x))ᶜ = 0 :=
    (prob_compl_eq_zero_iff measurableSet_Icc).mpr hSfull
  have hSI : Set.Icc (piMinus P x) (piPlus P x) ⊆ Set.Icc 0 1 :=
    Set.Icc_subset_Icc hm0 hp1
  have hI : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hSI) hSc
  -- a set `T` containing the singleton or the open interval has positive mass on `[0,1]`
  have key : ∀ T : Set ℝ, (piMinus P x = piPlus P x → piMinus P x ∈ T) →
      Set.Ioo (piMinus P x) (piPlus P x) ⊆ T → 0 < ν (T ∩ Set.Icc 0 1) := by
    intro T hT1 hT2
    rcases hmp.lt_or_eq with hlt | heq
    · refine lt_of_lt_of_le (hA1 hlt) (measure_mono fun π hπ => ⟨hT2 hπ, hSI ?_⟩)
      exact ⟨hπ.1.le, hπ.2.le⟩
    · have : Set.Icc (piMinus P x) (piPlus P x) ⊆ T ∩ Set.Icc 0 1 := by
        intro π hπ
        have : π = piMinus P x := by rw [← heq] at hπ; exact le_antisymm hπ.2 hπ.1
        subst this
        exact ⟨hT1 heq, hSI hπ⟩
      exact lt_of_lt_of_le zero_lt_one (hSfull ▸ measure_mono this)
  have hHL : 0 < P.H - P.L := sub_pos.mpr P.hLH
  constructor
  · intro hlt
    have hpos : 0 < ∫ π, (1 - f P.al π .high) ∂ν := by
      refine integral_pos_of (measurable_const.sub (f_measurable _ _)) hI
        (fun π h => ?_) (T := Set.Iio 1) (fun π h => ?_) (key _ (fun _ => hlt) ?_)
      · have := f_bounds P.hal_lo P.hal_hi h.1 h.2 .high
        constructor <;> linarith
      · have := (f_bounds P.hal_lo P.hal_hi h.2.1 h.2.2 .high).2.2.1 h.1
        linarith
      · exact fun π hπ => lt_of_lt_of_le hπ.2 hp1
    have hint := f_integrable (ν := ν) P.hal_lo P.hal_hi hI .high
    rw [integral_sub (integrable_const _) hint] at hpos
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hpos
    nlinarith
  · intro hlt
    have hpos : 0 < ∫ π, f P.al π .low ∂ν := by
      refine integral_pos_of (f_measurable _ _) hI
        (fun π h => ?_) (T := Set.Ioi 0) (fun π h => ?_) (key _ (fun h => h ▸ hlt) ?_)
      · have := f_bounds P.hal_lo P.hal_hi h.1 h.2 .low
        exact ⟨this.1, this.2.1⟩
      · exact (f_bounds P.hal_lo P.hal_hi h.2.1 h.2.2 .low).2.2.2 h.1
      · exact fun π hπ => lt_of_le_of_lt hm0 hπ.1
    nlinarith
