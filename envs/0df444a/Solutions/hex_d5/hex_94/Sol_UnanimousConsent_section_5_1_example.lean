-- Prove2me | solution 1 for UnanimousConsent.section_5_1_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:43:50.106764+00:00
-- url     : https://prove2.me/submissions/ed078965-9a45-4f1b-84fb-f2159727edda

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_9d.hex_89.Def_UnanimousConsent_Tests
import Definitions.hex_5d.hex_ec.Def_UnanimousConsent_Outcomes
import Definitions.hex_75.hex_27.Def_UnanimousConsent_PStar
import Definitions.hex_c8.hex_7c.Def_UnanimousConsent_Shapes
import Definitions.hex_f0.hex_02.Def_UnanimousConsent_Examples
import Definitions.hex_75.hex_c9.Def_UnanimousConsent_Screening
import Theorems.hex_2d.hex_83.Thm_ProbabilityMeasureSpace_secondCountableTopology
import Theorems.hex_21.hex_a3.Thm_komlos_L1

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace UnanimousConsent
namespace PostLib

lemma meas_toMeasure : Measurable (fun ψ : Posterior => (ψ : Measure ℝ)) := measurable_subtype_coe

lemma meas_eval {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (fun ψ : Posterior => (ψ : Measure ℝ) B) :=
  (Measure.measurable_coe hB).comp meas_toMeasure

lemma eq_of_Iic_rat {φ ψ : Posterior}
    (h : ∀ q : ℚ, (φ : Measure ℝ) (Iic (q:ℝ)) = (ψ : Measure ℝ) (Iic q)) : φ = ψ := by
  apply Subtype.ext
  change (φ : Measure ℝ) = (ψ : Measure ℝ)
  refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat)
    Real.isPiSystem_Iic_rat ?_ (by simp)
  intro s hs
  simp only [mem_iUnion, mem_singleton_iff] at hs
  obtain ⟨q, rfl⟩ := hs
  exact h q

instance : MeasurableSingletonClass Posterior := ⟨fun ψ => by
  have e : ({ψ} : Set Posterior) =
      ⋂ q : ℚ, {φ : Posterior | (φ : Measure ℝ) (Iic (q:ℝ)) = (ψ : Measure ℝ) (Iic q)} := by
    ext φ
    simp only [mem_singleton_iff, mem_iInter, mem_setOf_eq]
    constructor
    · rintro rfl q; rfl
    · exact eq_of_Iic_rat
  rw [e]
  exact MeasurableSet.iInter fun q => meas_eval measurableSet_Iic (measurableSet_singleton _)⟩

lemma intg_bdd (ψ : Posterior) {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ} (hb : ∀ x, |h x| ≤ C) :
    Integrable h (ψ : Measure ℝ) :=
  Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hb x)

lemma int_eq_lint (ψ : Posterior) {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ}
    (hb : ∀ x, |h x| ≤ C) :
    ∫ x, h x ∂(ψ : Measure ℝ) = (∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ)).toReal -
      (∫⁻ x, ENNReal.ofReal (-h x) ∂(ψ : Measure ℝ)).toReal :=
  integral_eq_lintegral_pos_part_sub_lintegral_neg_part (intg_bdd ψ hh hb)

lemma meas_int {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ} (hb : ∀ x, |h x| ≤ C) :
    Measurable (fun ψ : Posterior => ∫ x, h x ∂(ψ : Measure ℝ)) := by
  have e : (fun ψ : Posterior => ∫ x, h x ∂(ψ : Measure ℝ)) = fun (ψ : Posterior) =>
      (∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ)).toReal -
      (∫⁻ x, ENNReal.ofReal (-h x) ∂(ψ : Measure ℝ)).toReal := funext fun ψ => int_eq_lint ψ hh hb
  rw [e]
  refine Measurable.sub ?_ ?_
  · exact ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hh)).comp
      meas_toMeasure).ennreal_toReal
  · exact ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hh.neg)).comp
      meas_toMeasure).ennreal_toReal

/-- the pooled (unnormalized) measure of the posteriors in `A`. -/
noncomputable def pool (τ : Measure Posterior) (A : Set Posterior) : Measure ℝ :=
  Measure.join ((τ.restrict A).map (fun ψ : Posterior => (ψ : Measure ℝ)))

lemma pool_apply (τ : Measure Posterior) (A : Set Posterior) {B : Set ℝ} (hB : MeasurableSet B) :
    pool τ A B = ∫⁻ ψ in A, (ψ : Measure ℝ) B ∂τ := by
  rw [pool, Measure.join_apply hB, lintegral_map (Measure.measurable_coe hB) meas_toMeasure]

lemma pool_lint (τ : Measure Posterior) (A : Set Posterior) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(pool τ A) = ∫⁻ ψ in A, ∫⁻ x, f x ∂(ψ : Measure ℝ) ∂τ := by
  rw [pool, Measure.lintegral_join hf.aemeasurable,
    lintegral_map (Measure.measurable_lintegral hf) meas_toMeasure]

lemma pool_univ (τ : Measure Posterior) (A : Set Posterior) : pool τ A univ = τ A := by
  rw [pool_apply τ A MeasurableSet.univ]
  simp

instance (τ : Measure Posterior) [IsFiniteMeasure τ] (A : Set Posterior) :
    IsFiniteMeasure (pool τ A) := ⟨by rw [pool_univ]; exact measure_lt_top _ _⟩

lemma lint_le (ψ : Posterior) {h : ℝ → ℝ} {C : ℝ} (hb : ∀ x, |h x| ≤ C) :
    ∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ) ≤ ENNReal.ofReal C := by
  calc ∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ) ≤ ∫⁻ _, ENNReal.ofReal C ∂(ψ : Measure ℝ) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hb x))
    _ = ENNReal.ofReal C := by simp

lemma pool_int (τ : Measure Posterior) [IsFiniteMeasure τ] (A : Set Posterior)
    {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ} (hb : ∀ x, |h x| ≤ C) :
    ∫ x, h x ∂(pool τ A) = ∫ ψ in A, ∫ x, h x ∂(ψ : Measure ℝ) ∂τ := by
  have hint : Integrable h (pool τ A) :=
    Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hb x)
  have hbn : ∀ x, |-h x| ≤ C := fun x => by rw [abs_neg]; exact hb x
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
    pool_lint τ A (f := fun x => ENNReal.ofReal (h x)) (ENNReal.measurable_ofReal.comp hh),
    pool_lint τ A (f := fun x => ENNReal.ofReal (-h x)) (ENNReal.measurable_ofReal.comp hh.neg)]
  have m1 : Measurable (fun ψ : Posterior => ∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ)) :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hh)).comp meas_toMeasure
  have m2 : Measurable (fun ψ : Posterior => ∫⁻ x, ENNReal.ofReal (-h x) ∂(ψ : Measure ℝ)) :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hh.neg)).comp meas_toMeasure
  have i1 : Integrable (fun ψ : Posterior =>
      (∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ)).toReal) (τ.restrict A) :=
    Integrable.of_bound m1.ennreal_toReal.aestronglyMeasurable (C ⊔ 0) (ae_of_all _ fun ψ => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      calc _ ≤ (ENNReal.ofReal C).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
              (lint_le ψ hb)
        _ ≤ C ⊔ 0 := by rw [ENNReal.toReal_ofReal'])
  have i2 : Integrable (fun ψ : Posterior =>
      (∫⁻ x, ENNReal.ofReal (-h x) ∂(ψ : Measure ℝ)).toReal) (τ.restrict A) :=
    Integrable.of_bound m2.ennreal_toReal.aestronglyMeasurable (C ⊔ 0) (ae_of_all _ fun ψ => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      calc _ ≤ (ENNReal.ofReal C).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
              (lint_le ψ hbn)
        _ ≤ C ⊔ 0 := by rw [ENNReal.toReal_ofReal'])
  have e : (fun ψ : Posterior => ∫ x, h x ∂(ψ : Measure ℝ)) = fun (ψ : Posterior) =>
      (∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ)).toReal -
      (∫⁻ x, ENNReal.ofReal (-h x) ∂(ψ : Measure ℝ)).toReal := funext fun ψ => int_eq_lint ψ hh hb
  rw [e, integral_sub i1 i2, integral_toReal m1.aemeasurable, integral_toReal m2.aemeasurable]
  · exact ae_of_all _ fun ψ => (lint_le ψ hbn).trans_lt ENNReal.ofReal_lt_top
  · exact ae_of_all _ fun ψ => (lint_le ψ hb).trans_lt ENNReal.ofReal_lt_top


instance : SecondCountableTopology Posterior :=
  ProbabilityMeasureSpace.secondCountableTopology (X := ℝ)

lemma realizable_ae (τ : Measure Posterior) : ∀ᵐ ψ ∂τ, ψ ∈ realizable τ :=
  Measure.support_mem_ae

lemma pool_le (τ : Measure Posterior) (A : Set Posterior) : pool τ A ≤ pool τ univ := by
  refine Measure.le_iff.mpr fun B hB => ?_
  rw [pool_apply τ A hB, pool_apply τ univ hB, Measure.restrict_univ]
  exact setLIntegral_le_lintegral _ _

lemma pool_add (τ : Measure Posterior) {A : Set Posterior} (hA : MeasurableSet A) :
    pool τ A + pool τ Aᶜ = pool τ univ := by
  ext B hB
  rw [Measure.add_apply, pool_apply τ A hB, pool_apply τ Aᶜ hB, pool_apply τ univ hB,
    Measure.restrict_univ, lintegral_add_compl _ hA]

lemma pool_eq_G {G : Measure ℝ} [IsFiniteMeasure G] {τ : Measure Posterior} (hτ : IsTest G τ) :
    pool τ univ = G := by
  have := hτ.1
  ext B hB
  rw [pool_apply τ univ hB, Measure.restrict_univ]
  have h2 := hτ.2 B hB
  have hint : Integrable (fun ψ : Posterior => (ψ : Measure ℝ).real B) τ :=
    Integrable.of_bound (meas_eval hB).ennreal_toReal.aestronglyMeasurable 1
      (ae_of_all _ fun ψ => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [← ENNReal.ofReal_toReal (measure_ne_top G B), ← measureReal_def, ← h2,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ψ => measureReal_nonneg)]
  congr 1; funext ψ
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma ae_post_Θ {G : Measure ℝ} [IsFiniteMeasure G] {τ : Measure Posterior} (hτ : IsTest G τ)
    (hG : G stateSpaceᶜ = 0) : ∀ᵐ ψ : Posterior ∂τ, (ψ : Measure ℝ) stateSpaceᶜ = 0 := by
  have hm : MeasurableSet (stateSpaceᶜ : Set ℝ) := measurableSet_Icc.compl
  have h0 : ∫⁻ ψ : Posterior, (ψ : Measure ℝ) stateSpaceᶜ ∂τ = 0 := by
    rw [← Measure.restrict_univ (μ := τ), ← pool_apply τ univ hm, pool_eq_G hτ, hG]
  exact (lintegral_eq_zero_iff (meas_eval hm)).mp h0


/-- normalized pooled posterior (default `d` if the mass is zero). -/
noncomputable def npool (τ : Measure Posterior) [IsFiniteMeasure τ] (S : Set Posterior)
    (d : Posterior) : Posterior :=
  if h : τ S ≠ 0 then ⟨(τ S)⁻¹ • pool τ S, ⟨by
    rw [Measure.smul_apply, pool_univ, smul_eq_mul, ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩⟩
  else d

lemma npool_coe (τ : Measure Posterior) [IsFiniteMeasure τ] {S : Set Posterior} (d : Posterior)
    (h : τ S ≠ 0) : (npool τ S d : Measure ℝ) = (τ S)⁻¹ • pool τ S := by
  simp [npool, h]

lemma npool_null {G : Measure ℝ} [IsFiniteMeasure G] (τ : Measure Posterior) [IsFiniteMeasure τ]
    (hτ : IsTest G τ) {S : Set Posterior} (d : Posterior) (h : τ S ≠ 0) {B : Set ℝ}
    (hB : G B = 0) : (npool τ S d : Measure ℝ) B = 0 := by
  rw [npool_coe τ d h, Measure.smul_apply]
  have : pool τ S B = 0 := measure_mono_null_of_le (pool_le τ S) (by rw [pool_eq_G hτ]; exact hB)
  simp [this]
where
  measure_mono_null_of_le {μ ν : Measure ℝ} (hle : μ ≤ ν) {B : Set ℝ} (hB : ν B = 0) : μ B = 0 :=
    le_antisymm ((Measure.le_iff'.mp hle B).trans hB.le) (zero_le)

lemma npool_int (τ : Measure Posterior) [IsFiniteMeasure τ] {S : Set Posterior} (d : Posterior)
    (h : τ S ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂(npool τ S d : Measure ℝ) =
      (τ.real S)⁻¹ * ∫ ψ in S, ∫ x, f x ∂(ψ : Measure ℝ) ∂τ := by
  rw [npool_coe τ d h, integral_smul_measure, pool_int τ S hf hb, ENNReal.toReal_inv,
    smul_eq_mul, measureReal_def]

lemma npool_real (τ : Measure Posterior) [IsFiniteMeasure τ] {S : Set Posterior} (d : Posterior)
    (h : τ S ≠ 0) (B : Set ℝ) :
    τ.real S * (npool τ S d : Measure ℝ).real B = (pool τ S).real B := by
  rw [measureReal_def, measureReal_def, npool_coe τ d h, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ← mul_assoc, ← ENNReal.toReal_mul,
    ENNReal.mul_inv_cancel h (measure_ne_top _ _), ENNReal.toReal_one, one_mul, measureReal_def]

lemma two_int {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (x y : Posterior) (f : Posterior → ℝ) :
    ∫ ψ, f ψ ∂(a • Measure.dirac x + b • Measure.dirac y) = a.toReal * f x + b.toReal * f y := by
  have i1 : Integrable f (a • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ha
  have i2 : Integrable f (b • Measure.dirac y) :=
    (integrable_dirac (by simp)).smul_measure hb
  rw [integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, smul_eq_mul, smul_eq_mul]

lemma two_supp (a b : ℝ≥0∞) (x y : Posterior) :
    realizable (a • Measure.dirac x + b • Measure.dirac y) ⊆ {x, y} := by
  apply Measure.support_subset_of_isClosed (Set.toFinite _).isClosed
  rw [mem_ae_iff]
  have hm : MeasurableSet ({x, y} : Set Posterior)ᶜ := (Set.toFinite _).measurableSet.compl
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hm,
    Measure.dirac_apply' _ hm]
  simp

end PostLib
end UnanimousConsent
namespace UCAcc

/-- Acceptance intersection lemma. -/
lemma upset_mass {F : Measure ℝ} [IsFiniteMeasure F] {Λ L : Set ℝ} (hΛ : F Λᶜ = 0)
    (hLΛ : L ⊆ Λ) (hup : ∀ l ∈ L, ∀ l' ∈ Λ, l ≤ l' → l' ∈ L) {r : ℝ} (hrΛ : r ≤ F.real Λ)
    (hr : ∀ x ∈ Λ \ L, r ≤ F.real (Ioi x)) : r ≤ F.real L := by
  set D := Λ \ L with hD
  have key : ∀ s : ℝ, (∀ l ∈ Λ, s < l → l ∈ L) → F.real (Ioi s) ≤ F.real L := by
    intro s hs
    calc F.real (Ioi s) = F.real (Ioi s ∩ Λ) := by
          rw [measureReal_def, measureReal_def, measure_inter_conull hΛ]
      _ ≤ F.real L := measureReal_mono (fun l hl => hs l hl.2 hl.1)
  have key2 : ∀ s : ℝ, (∀ l ∈ Λ, s ≤ l → l ∈ L) → F.real (Ici s) ≤ F.real L := by
    intro s hs
    calc F.real (Ici s) = F.real (Ici s ∩ Λ) := by
          rw [measureReal_def, measureReal_def, measure_inter_conull hΛ]
      _ ≤ F.real L := measureReal_mono (fun l hl => hs l hl.2 hl.1)
  rcases D.eq_empty_or_nonempty with hDe | hDne
  · have : L = Λ := by
      apply Subset.antisymm hLΛ; intro l hl
      by_contra h; exact (hDe ▸ (show l ∈ D from ⟨hl, h⟩) : l ∈ (∅ : Set ℝ))
    rw [this]; exact hrΛ
  by_cases hbdd : BddAbove D
  · set s := sSup D
    by_cases hsD : s ∈ D
    · refine (hr s hsD).trans (key s fun l hl hsl => ?_)
      by_contra h
      exact not_le.mpr hsl (le_csSup hbdd ⟨hl, h⟩)
    · obtain ⟨x, _, hx, hxD⟩ := exists_seq_tendsto_sSup hDne hbdd
      have hlt : ∀ n, x n < s := fun n =>
        lt_of_le_of_ne (le_csSup hbdd (hxD n)) (fun h => hsD (h ▸ hxD n))
      -- `Ioi (x n)` decreases to `Ici s` along a subsequence; use the limit inequality
      have hlim : Tendsto (fun n => F.real (Ioi (x n))) atTop (𝓝 (F.real (Ici s))) := by
        -- monotone x, so Ioi (x n) antitone
        have hmono : Antitone (fun n => Ioi (x n)) := fun a b hab => Ioi_subset_Ioi (‹Monotone x› hab)
        have hinter : (⋂ n, Ioi (x n)) = Ici s := by
          ext l; simp only [mem_iInter, mem_Ioi, mem_Ici]
          constructor
          · intro h; exact le_of_tendsto' hx (fun n => (h n).le)
          · intro h n; exact lt_of_lt_of_le (hlt n) h
        have := tendsto_measure_iInter_atTop (μ := F) (fun n => measurableSet_Ioi.nullMeasurableSet)
          hmono ⟨0, measure_ne_top _ _⟩
        rw [hinter] at this
        simpa [Function.comp_def, measureReal_def] using
          (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
      refine (ge_of_tendsto' hlim (fun n => hr (x n) (hxD n))).trans ?_
      exact key2 s fun l hl hsl => by
          by_contra h
          have : l ≤ s := le_csSup hbdd ⟨hl, h⟩
          exact hsD (le_antisymm this hsl ▸ ⟨hl, h⟩)
  · -- `D` unbounded: `r ≤ 0`
    have hex : ∀ n : ℕ, ∃ x ∈ D, (n : ℝ) ≤ x := by
      intro n; by_contra h; push Not at h; exact hbdd ⟨n, fun x hx => (h x hx).le⟩
    choose x hxD hxn using hex
    have hlim : Tendsto (fun n : ℕ => F.real (Ioi (n : ℝ))) atTop (𝓝 0) := by
      have hmono : Antitone (fun n : ℕ => Ioi (n : ℝ)) := fun a b hab =>
        Ioi_subset_Ioi (by exact_mod_cast hab)
      have hinter : (⋂ n : ℕ, Ioi (n : ℝ)) = ∅ := by
        ext l; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
        obtain ⟨n, hn⟩ := exists_nat_ge l; exact ⟨n, hn⟩
      have := tendsto_measure_iInter_atTop (μ := F) (fun n => measurableSet_Ioi.nullMeasurableSet)
        hmono ⟨0, measure_ne_top _ _⟩
      rw [hinter, measure_empty] at this
      simpa [Function.comp_def, measureReal_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
    have : r ≤ 0 := ge_of_tendsto' hlim (fun n =>
      (hr (x n) (hxD n)).trans (measureReal_mono (Ioi_subset_Ioi (hxn n)) (measure_ne_top _ _)))
    exact this.trans measureReal_nonneg

end UCAcc
namespace UCNP

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

lemma cont_Ici (hμ : ∀ x, μ {x} = 0) {h : ℝ → ℝ} (hh : Integrable h μ) :
    Continuous (fun t => ∫ x in Ici t, h x ∂μ) := by
  simp_rw [← integral_indicator measurableSet_Ici]
  rw [continuous_iff_continuousAt]
  intro t0
  apply continuousAt_of_dominated (bound := fun x => ‖h x‖)
  · exact Eventually.of_forall fun t => (hh.indicator measurableSet_Ici).aestronglyMeasurable
  · refine Eventually.of_forall fun t => Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Ici t
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  · exact hh.norm
  · have : ∀ᵐ x ∂μ, x ≠ t0 := by rw [ae_iff]; simpa using hμ t0
    filter_upwards [this] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hlt
    · have e : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 t0] fun t => (Ici t).indicator h x := by
        filter_upwards [Ioi_mem_nhds hlt] with t ht
        simp [indicator, not_le.mpr (show x < t from ht)]
      exact continuousAt_const.congr e
    · have e : (fun _ : ℝ => h x) =ᶠ[𝓝 t0] fun t => (Ici t).indicator h x := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
        simp [indicator, (show t ≤ x from le_of_lt ht)]
      exact continuousAt_const.congr e

/-- the Neyman–Pearson family. -/
def Pc (f g : ℝ → ℝ) (c : ℝ) : Set ℝ := {x | 0 < f x + c * g x}
def Zp (f g : ℝ → ℝ) (c : ℝ) : Set ℝ := {x | f x + c * g x = 0 ∧ 0 < g x}
def Zn (f g : ℝ → ℝ) (c : ℝ) : Set ℝ := {x | f x + c * g x = 0 ∧ g x < 0}
def Rcs (f g : ℝ → ℝ) (c s : ℝ) : Set ℝ := Pc f g c ∪ (Zp f g c ∩ Iio s) ∪ (Zn f g c ∩ Ici s)

variable {f g : ℝ → ℝ}

lemma meas_Pc (hf : Measurable f) (hg : Measurable g) (c : ℝ) : MeasurableSet (Pc f g c) :=
  measurableSet_lt measurable_const (hf.add (hg.const_mul c))
lemma meas_Zp (hf : Measurable f) (hg : Measurable g) (c : ℝ) : MeasurableSet (Zp f g c) :=
  (measurableSet_eq_fun (hf.add (hg.const_mul c)) measurable_const).inter
    (measurableSet_lt measurable_const hg)
lemma meas_Zn (hf : Measurable f) (hg : Measurable g) (c : ℝ) : MeasurableSet (Zn f g c) :=
  (measurableSet_eq_fun (hf.add (hg.const_mul c)) measurable_const).inter
    (measurableSet_lt hg measurable_const)
lemma meas_Rcs (hf : Measurable f) (hg : Measurable g) (c s : ℝ) : MeasurableSet (Rcs f g c s) :=
  ((meas_Pc hf hg c).union ((meas_Zp hf hg c).inter measurableSet_Iio)).union
    ((meas_Zn hf hg c).inter measurableSet_Ici)

/-- `(f + c g) 1_R = (f + c g)^+`. -/
lemma indicator_Rcs (c s x : ℝ) :
    (Rcs f g c s).indicator (fun x => f x + c * g x) x = max (f x + c * g x) 0 := by
  by_cases hx : x ∈ Rcs f g c s
  · rw [indicator_of_mem hx]
    rcases hx with (hx | hx) | hx
    · exact (max_eq_left (le_of_lt hx)).symm
    · rw [hx.1.1]; simp
    · rw [hx.1.1]; simp
  · rw [indicator_of_notMem hx]
    have : ¬ (0 < f x + c * g x) := fun h => hx (Or.inl (Or.inl h))
    exact (max_eq_right (not_lt.mp this)).symm

lemma int_Rcs_lin (hfi : Integrable f μ) (hgi : Integrable g μ) (hf : Measurable f)
    (hg : Measurable g) (c s : ℝ) :
    ∫ x in Rcs f g c s, f x ∂μ + c * ∫ x in Rcs f g c s, g x ∂μ =
      ∫ x, max (f x + c * g x) 0 ∂μ := by
  rw [← integral_const_mul, ← integral_add hfi.integrableOn (hgi.const_mul c).integrableOn,
    ← integral_indicator (meas_Rcs hf hg c s)]
  congr 1; funext x; exact indicator_Rcs c s x


lemma disj_PZp {c x : ℝ} (h1 : x ∈ Pc f g c) (h2 : x ∈ Zp f g c) : False := by
  simp only [Pc, Zp, mem_setOf_eq] at h1 h2; linarith [h2.1]
lemma disj_PZn {c x : ℝ} (h1 : x ∈ Pc f g c) (h2 : x ∈ Zn f g c) : False := by
  simp only [Pc, Zn, mem_setOf_eq] at h1 h2; linarith [h2.1]
lemma disj_ZpZn {c x : ℝ} (h1 : x ∈ Zp f g c) (h2 : x ∈ Zn f g c) : False := by
  simp only [Zp, Zn, mem_setOf_eq] at h1 h2; linarith [h1.2, h2.2]

lemma indicator_Rcs_g (c s x : ℝ) :
    (Rcs f g c s).indicator g x = (Pc f g c ∪ Zp f g c).indicator g x
      - (Ici s).indicator ((Zp f g c).indicator g) x + (Ici s).indicator ((Zn f g c).indicator g) x := by
  by_cases hP : x ∈ Pc f g c
  · have hx : x ∈ Rcs f g c s := Or.inl (Or.inl hP)
    have hzp : x ∉ Zp f g c := fun h => disj_PZp hP h
    have hzn : x ∉ Zn f g c := fun h => disj_PZn hP h
    simp [indicator, hx, hP, hzp, hzn]
  by_cases hp : x ∈ Zp f g c
  · have hzn : x ∉ Zn f g c := fun h => disj_ZpZn hp h
    by_cases hs : x ∈ Ici s
    · have hx : x ∉ Rcs f g c s := by
        rintro ((h | h) | h)
        · exact hP h
        · exact not_lt.mpr (mem_Ici.mp hs) h.2
        · exact hzn h.1
      simp [indicator, hx, hp, hzn, hs]
    · have hx : x ∈ Rcs f g c s := Or.inl (Or.inr ⟨hp, mem_Iio.mpr (not_le.mp hs)⟩)
      simp [indicator, hx, hp, hzn, hs]
  by_cases hn : x ∈ Zn f g c
  · by_cases hs : x ∈ Ici s
    · have hx : x ∈ Rcs f g c s := Or.inr ⟨hn, hs⟩
      simp [indicator, hx, hp, hn, hs, hP]
    · have hx : x ∉ Rcs f g c s := by
        rintro ((h | h) | h)
        · exact hP h
        · exact hp h.1
        · exact hs h.2
      simp [indicator, hx, hp, hn, hs, hP]
  · have hx : x ∉ Rcs f g c s := by
      rintro ((h | h) | h)
      · exact hP h
      · exact hp h.1
      · exact hn h.1
    simp [indicator, hx, hp, hn, hP]

lemma cont_k (hμ : ∀ x, μ {x} = 0) (hgi : Integrable g μ) (hf : Measurable f) (hg : Measurable g)
    (c : ℝ) : Continuous (fun s => ∫ x in Rcs f g c s, g x ∂μ) := by
  have hzp := hgi.indicator (meas_Zp hf hg c)
  have hzn := hgi.indicator (meas_Zn hf hg c)
  have hpz := hgi.indicator ((meas_Pc hf hg c).union (meas_Zp hf hg c))
  have e : (fun s => ∫ x in Rcs f g c s, g x ∂μ) = fun s =>
      ∫ x, (Pc f g c ∪ Zp f g c).indicator g x ∂μ
        - ∫ x in Ici s, (Zp f g c).indicator g x ∂μ + ∫ x in Ici s, (Zn f g c).indicator g x ∂μ := by
    funext s
    rw [← integral_indicator (meas_Rcs hf hg c s), ← integral_indicator measurableSet_Ici,
      ← integral_indicator measurableSet_Ici]
    have hB := hzp.indicator (measurableSet_Ici (a := s))
    have hC := hzn.indicator (measurableSet_Ici (a := s))
    calc ∫ x, (Rcs f g c s).indicator g x ∂μ
        = ∫ x, ((Pc f g c ∪ Zp f g c).indicator g x
            - (Ici s).indicator ((Zp f g c).indicator g) x
            + (Ici s).indicator ((Zn f g c).indicator g) x) ∂μ := by
          congr 1; funext x; exact indicator_Rcs_g c s x
      _ = _ := by
          rw [integral_add (f := fun x => (Pc f g c ∪ Zp f g c).indicator g x
            - (Ici s).indicator ((Zp f g c).indicator g) x) (hpz.sub hB) hC, integral_sub hpz hB]
  rw [e]
  exact (continuous_const.sub (cont_Ici hμ hzp)).add (cont_Ici hμ hzn)


lemma lim_sets {S : ℕ → Set ℝ} {L : Set ℝ} (hS : ∀ n, MeasurableSet (S n)) (hL : MeasurableSet L)
    (hconv : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, (x ∈ S n ↔ x ∈ L)) {h : ℝ → ℝ} (hh : Integrable h μ) :
    Tendsto (fun n => ∫ x in S n, h x ∂μ) atTop (𝓝 (∫ x in L, h x ∂μ)) := by
  simp_rw [← integral_indicator (hS _), ← integral_indicator hL]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖h x‖)
  · exact fun n => (hh.indicator (hS n)).aestronglyMeasurable
  · exact hh.norm
  · intro n; refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ S n
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  · filter_upwards [hconv] with x hx
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hx] with n hn
    by_cases h1 : x ∈ L
    · rw [indicator_of_mem (hn.mpr h1), indicator_of_mem h1]
    · rw [indicator_of_notMem (fun h => h1 (hn.mp h)), indicator_of_notMem h1]

lemma ptwise_right {c : ℕ → ℝ} {c0 : ℝ} (hc : Tendsto c atTop (𝓝 c0)) (hgt : ∀ n, c0 < c n)
    (x : ℝ) : ∀ᶠ n in atTop, (x ∈ Pc f g (c n) ∪ Zp f g (c n) ↔ x ∈ Pc f g c0 ∪ Zp f g c0) := by
  have ht : Tendsto (fun n => f x + c n * g x) atTop (𝓝 (f x + c0 * g x)) :=
    tendsto_const_nhds.add (hc.mul_const _)
  simp only [Pc, Zp, mem_union, mem_setOf_eq]
  rcases lt_trichotomy (f x + c0 * g x) 0 with hd | hd | hd
  · filter_upwards [ht.eventually (gt_mem_nhds hd)] with n hn
    constructor
    · rintro (h | h) <;> [linarith; linarith [h.1]]
    · rintro (h | h) <;> [linarith; linarith [h.1]]
  · refine Eventually.of_forall fun n => ?_
    have e : f x + c n * g x = (c n - c0) * g x := by linarith
    have hpos := sub_pos.mpr (hgt n)
    rw [e]
    rcases lt_trichotomy (g x) 0 with hg | hg | hg
    · constructor
      · rintro (h | h)
        · nlinarith
        · linarith [h.2]
      · rintro (h | h) <;> [linarith; linarith [h.2]]
    · have hf0 : f x = 0 := by rw [hg] at hd; linarith
      simp [hg, hf0]
    · constructor
      · intro _; exact Or.inr ⟨hd, hg⟩
      · intro _; exact Or.inl (mul_pos hpos hg)
  · filter_upwards [ht.eventually (lt_mem_nhds hd)] with n hn
    exact ⟨fun _ => Or.inl hd, fun _ => Or.inl hn⟩

lemma ptwise_left {c : ℕ → ℝ} {c0 : ℝ} (hc : Tendsto c atTop (𝓝 c0)) (hlt : ∀ n, c n < c0)
    (x : ℝ) : ∀ᶠ n in atTop, (x ∈ Pc f g (c n) ∪ Zp f g (c n) ↔ x ∈ Pc f g c0 ∪ Zn f g c0) := by
  have ht : Tendsto (fun n => f x + c n * g x) atTop (𝓝 (f x + c0 * g x)) :=
    tendsto_const_nhds.add (hc.mul_const _)
  simp only [Pc, Zp, Zn, mem_union, mem_setOf_eq]
  rcases lt_trichotomy (f x + c0 * g x) 0 with hd | hd | hd
  · filter_upwards [ht.eventually (gt_mem_nhds hd)] with n hn
    constructor
    · rintro (h | h) <;> [linarith; linarith [h.1]]
    · rintro (h | h) <;> [linarith; linarith [h.1]]
  · refine Eventually.of_forall fun n => ?_
    have e : f x + c n * g x = (c n - c0) * g x := by linarith
    have hneg := sub_neg.mpr (hlt n)
    rw [e]
    rcases lt_trichotomy (g x) 0 with hg | hg | hg
    · constructor
      · intro _; exact Or.inr ⟨hd, hg⟩
      · intro _; exact Or.inl (mul_pos_of_neg_of_neg hneg hg)
    · have hf0 : f x = 0 := by rw [hg] at hd; linarith
      simp [hg, hf0]
    · constructor
      · rintro (h | h)
        · nlinarith
        · exact absurd h.1 (by nlinarith)
      · rintro (h | h) <;> [linarith; linarith [h.2]]
  · filter_upwards [ht.eventually (lt_mem_nhds hd)] with n hn
    exact ⟨fun _ => Or.inl hd, fun _ => Or.inl hn⟩

lemma ptwise_top {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) (x : ℝ) :
    ∀ᶠ n in atTop, (x ∈ Pc f g (c n) ∪ Zp f g (c n) ↔ x ∈ {y | 0 < g y} ∪ {y | g y = 0 ∧ 0 < f y}) := by
  simp only [Pc, Zp, mem_union, mem_setOf_eq]
  rcases lt_trichotomy (g x) 0 with hg | hg | hg
  · have ht : Tendsto (fun n => f x + c n * g x) atTop atBot :=
      tendsto_atBot_add_const_left _ _ (hc.atTop_mul_const_of_neg hg)
    filter_upwards [ht.eventually (eventually_lt_atBot 0)] with n hn
    constructor
    · rintro (h | h) <;> [linarith; linarith [h.2]]
    · rintro (h | h) <;> [linarith; linarith [h.1]]
  · refine Eventually.of_forall fun n => ?_
    simp [hg]
  · have ht : Tendsto (fun n => f x + c n * g x) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (hc.atTop_mul_const hg)
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    exact ⟨fun _ => Or.inl hg, fun _ => Or.inl hn⟩


lemma Rcs_two {c x : ℝ} (hx : x < 2) : (x ∈ Rcs f g c 2 ↔ x ∈ Pc f g c ∪ Zp f g c) := by
  simp only [Rcs, mem_union, mem_inter_iff, mem_Iio, mem_Ici]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr h.1
    · exact absurd h.2 (not_le.mpr hx)
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h, hx⟩)

lemma Rcs_mtwo {c x : ℝ} (hx : -2 < x) : (x ∈ Rcs f g c (-2) ↔ x ∈ Pc f g c ∪ Zn f g c) := by
  simp only [Rcs, mem_union, mem_inter_iff, mem_Iio, mem_Ici]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact absurd h.2 (not_lt.mpr hx.le)
    · exact Or.inr h.1
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨h, hx.le⟩

/-- **Neyman–Pearson domination.** -/
theorem np_domination (hμ : ∀ x, μ {x} = 0) (hsupp : μ (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hfi : Integrable f μ) (hgi : Integrable g μ) (hf : Measurable f) (hg : Measurable g)
    {a b : ℝ} (h1 : ∀ c, 0 ≤ c → a + c * b ≤ ∫ x, max (f x + c * g x) 0 ∂μ)
    (h2 : b ≤ ∫ x, max (g x) 0 ∂μ) :
    ∃ R, MeasurableSet R ∧ a ≤ ∫ x in R, f x ∂μ ∧ b ≤ ∫ x in R, g x ∂μ := by
  have hae : ∀ᵐ x ∂μ, x ∈ Ioo (-2 : ℝ) 2 := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hsupp
    intro h; exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
  -- value of `f` on an NP set
  have fval : ∀ c s, ∫ x in Rcs f g c s, f x ∂μ =
      ∫ x, max (f x + c * g x) 0 ∂μ - c * ∫ x in Rcs f g c s, g x ∂μ := by
    intro c s; rw [← int_Rcs_lin hfi hgi hf hg c s]; ring
  -- exact hit
  have hit : ∀ c s, 0 ≤ c → ∫ x in Rcs f g c s, g x ∂μ = b →
      ∃ R, MeasurableSet R ∧ a ≤ ∫ x in R, f x ∂μ ∧ b ≤ ∫ x in R, g x ∂μ := by
    intro c s hc he
    refine ⟨_, meas_Rcs hf hg c s, ?_, he.ge⟩
    rw [fval, he]; linarith [h1 c hc]
  by_cases h0 : b ≤ ∫ x in Rcs f g 0 2, g x ∂μ
  · refine ⟨_, meas_Rcs hf hg 0 2, ?_, h0⟩
    rw [fval]; have := h1 0 le_rfl; simp only [zero_mul, add_zero] at this ⊢; linarith
  push Not at h0
  set C : Set ℝ := {c | 0 ≤ c ∧ ∫ x in Rcs f g c 2, g x ∂μ < b} with hC
  have hC0 : (0:ℝ) ∈ C := ⟨le_rfl, h0⟩
  by_cases hbdd : BddAbove C
  · -- bounded case
    have hcs0 : 0 ≤ sSup C := le_csSup hbdd hC0
    -- right limit: hi(c*) ≥ b
    have hhi : b ≤ ∫ x in Rcs f g (sSup C) 2, g x ∂μ := by
      let cn : ℕ → ℝ := fun n => sSup C + 1 / ((n:ℝ) + 1)
      have hcn : Tendsto cn atTop (𝓝 (sSup C)) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (sSup C)
        simpa [cn] using this
      have hgt : ∀ n, sSup C < cn n := fun n => by
        simp only [cn]; have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
        linarith
      have hlim := lim_sets (μ := μ) (S := fun n => Rcs f g (cn n) 2) (L := Rcs f g (sSup C) 2)
        (fun n => meas_Rcs hf hg _ _) (meas_Rcs hf hg _ _) (by
          filter_upwards [hae] with x hx
          filter_upwards [ptwise_right (f := f) (g := g) hcn hgt x] with n hn
          rw [Rcs_two hx.2, Rcs_two hx.2]; exact hn) hgi
      refine ge_of_tendsto' hlim (fun n => ?_)
      by_contra hlt; push Not at hlt
      have : cn n ≤ sSup C := le_csSup hbdd ⟨by linarith [hgt n], hlt⟩
      linarith [hgt n]
    have hnot : sSup C ∉ C := fun h => absurd hhi (not_le.mpr h.2)
    have hpos : 0 < sSup C := lt_of_le_of_ne hcs0 (fun h => hnot (h ▸ hC0))
    -- left limit: lo(c*) ≤ b
    have hlo : ∫ x in Rcs f g (sSup C) (-2), g x ∂μ ≤ b := by
      obtain ⟨u, _, hu, huC⟩ := exists_seq_tendsto_sSup ⟨0, hC0⟩ hbdd
      have hlt : ∀ n, u n < sSup C := fun n =>
        lt_of_le_of_ne (le_csSup hbdd (huC n)) (fun h => hnot (h ▸ huC n))
      have hlim := lim_sets (μ := μ) (S := fun n => Rcs f g (u n) 2) (L := Rcs f g (sSup C) (-2))
        (fun n => meas_Rcs hf hg _ _) (meas_Rcs hf hg _ _) (by
          filter_upwards [hae] with x hx
          filter_upwards [ptwise_left (f := f) (g := g) hu hlt x] with n hn
          rw [Rcs_two hx.2, Rcs_mtwo hx.1]; exact hn) hgi
      exact le_of_tendsto' hlim (fun n => (huC n).2.le)
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (show (-2:ℝ) ≤ 2 by norm_num)
      ((cont_k hμ hgi hf hg (sSup C)).continuousOn) ⟨hlo, hhi⟩
    exact hit _ _ hcs0 hs
  · -- unbounded case
    have hex : ∀ n : ℕ, ∃ c ∈ C, (n:ℝ) < c := by
      intro n; by_contra h; push Not at h; exact hbdd ⟨n, h⟩
    choose cn hcnC hcnn using hex
    have hcn : Tendsto cn atTop atTop :=
      tendsto_atTop_mono (fun n => (hcnn n).le) tendsto_natCast_atTop_atTop
    let L : Set ℝ := {y | 0 < g y} ∪ {y | g y = 0 ∧ 0 < f y}
    have hL : MeasurableSet L := (measurableSet_lt measurable_const hg).union
      ((measurableSet_eq_fun hg measurable_const).inter (measurableSet_lt measurable_const hf))
    have hconv : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, (x ∈ (fun n => Rcs f g (cn n) 2) n ↔ x ∈ L) := by
      filter_upwards [hae] with x hx
      filter_upwards [ptwise_top (f := f) (g := g) hcn x] with n hn
      rw [Rcs_two hx.2]; exact hn
    have hlimf := lim_sets (fun n => meas_Rcs hf hg _ _) hL hconv hfi
    refine ⟨L, hL, ge_of_tendsto' hlimf (fun n => ?_), ?_⟩
    · rw [fval]
      have := h1 (cn n) (hcnC n).1
      have h3 := (hcnC n).2
      nlinarith [(hcnC n).1]
    · have e : ∫ x in L, g x ∂μ = ∫ x, max (g x) 0 ∂μ := by
        rw [← integral_indicator hL]; congr 1; funext x
        by_cases hx : x ∈ L
        · rw [indicator_of_mem hx]
          rcases hx with h | h
          · exact (max_eq_left (le_of_lt h)).symm
          · rw [h.1]; simp
        · rw [indicator_of_notMem hx]
          have : ¬ 0 < g x := fun h => hx (Or.inl h)
          exact (max_eq_right (not_lt.mp this)).symm
      rw [e]; exact h2

end UCNP

namespace UnanimousConsent
namespace T1
open PostLib

lemma ind_bdd {h : ℝ → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ θ ∈ stateSpace, |h θ| ≤ C) (x : ℝ) :
    |stateSpace.indicator h x| ≤ C := by
  by_cases hx : x ∈ stateSpace
  · rw [indicator_of_mem hx]; exact hC x hx
  · rw [indicator_of_notMem hx]; simpa using hC0

lemma int_ind (ψ : Posterior) (hψ : (ψ : Measure ℝ) stateSpaceᶜ = 0) (h : ℝ → ℝ) :
    ∫ x, h x ∂(ψ : Measure ℝ) = ∫ x, stateSpace.indicator h x ∂(ψ : Measure ℝ) := by
  apply integral_congr_ae
  have : ∀ᵐ x ∂(ψ : Measure ℝ), x ∈ stateSpace := by rw [ae_iff]; exact hψ
  filter_upwards [this] with x hx
  rw [indicator_of_mem hx]

variable (E : Env) (hE : E.Standing)
include hE

lemma Cu_spec : ∃ C, 0 ≤ C ∧ ∀ θ ∈ stateSpace, |E.u θ| ≤ C := by
  obtain ⟨C, hC⟩ := hE.u_bdd
  obtain ⟨θ, hθ, _⟩ := hE.u_neg
  exact ⟨C, (abs_nonneg _).trans (hC θ hθ), hC⟩

lemma Cv_spec : ∃ C, 0 ≤ C ∧ ∀ θ ∈ stateSpace, ∀ l ∈ E.Λ, |E.v θ l| ≤ C := by
  obtain ⟨C, hC⟩ := hE.v_bdd
  by_cases hΛ : E.Λ.Nonempty
  · obtain ⟨l, hl⟩ := hΛ
    obtain ⟨θ, hθ, _⟩ := hE.v_neg l hl
    exact ⟨C, (abs_nonneg _).trans (hC θ hθ l hl), hC⟩
  · refine ⟨0, le_rfl, fun θ _ l hl => absurd ⟨l, hl⟩ hΛ⟩

lemma vl_meas (l : ℝ) : Measurable (fun θ => E.v θ l) :=
  hE.v_meas.comp (measurable_id.prodMk measurable_const)

/-- acceptance is an up-set. -/
lemma acc_up (ψ : Posterior) (hψ : (ψ : Measure ℝ) stateSpaceᶜ = 0) {l l' : ℝ} (hl : l ∈ E.Λ)
    (hl' : l' ∈ E.Λ) (hle : l ≤ l') (h : 0 ≤ agentGain E.v l ψ) : 0 ≤ agentGain E.v l' ψ := by
  obtain ⟨C, hC0, hC⟩ := Cv_spec E hE
  unfold agentGain at *
  rw [int_ind ψ hψ] at h ⊢
  refine h.trans (integral_mono (intg_bdd ψ ((vl_meas E hE l).indicator measurableSet_Icc)
    (ind_bdd hC0 fun θ hθ => hC θ hθ l hl))
    (intg_bdd ψ ((vl_meas E hE l').indicator measurableSet_Icc)
    (ind_bdd hC0 fun θ hθ => hC θ hθ l' hl')) fun x => ?_)
  by_cases hx : x ∈ stateSpace
  · simp only [indicator_of_mem hx]
    exact (hE.v_strictMono x hx).monotoneOn hl hl' hle
  · simp [indicator_of_notMem hx]


omit hE in
lemma q_nonneg (ψ : Posterior) : 0 ≤ acceptProb E ψ := measureReal_nonneg

section trust
variable {τ : Measure Posterior} {P : Set Posterior} (htr : E.IsTrustworthy τ P)
include htr
omit hE

lemma tr2 {ψ : Posterior} (hR : ψ ∈ realizable τ) (hP : ψ ∈ P) :
    0 ≤ meanPayoff E.u ψ * acceptProb E ψ := by
  have := htr ψ hR ψ hR
  simp only [deviation, onPath, indicator_of_mem hP] at this
  exact (le_max_left _ _).trans this

lemma tr3 {ψ ψt : Posterior} (hR : ψ ∈ realizable τ) (hP : ψ ∈ P) (hm : 0 < meanPayoff E.u ψ)
    (hRt : ψt ∈ realizable τ) (hPt : ψt ∈ P) : acceptProb E ψt ≤ acceptProb E ψ := by
  have := htr ψ hR ψt hRt
  simp only [deviation, onPath, indicator_of_mem hP, indicator_of_mem hPt] at this
  exact le_of_mul_le_mul_left ((le_max_right _ _).trans this) hm

lemma tr4 {ψ ψt : Posterior} (hR : ψ ∈ realizable τ) (hP : ψ ∉ P)
    (hRt : ψt ∈ realizable τ) (hPt : ψt ∈ P) : meanPayoff E.u ψ * acceptProb E ψt ≤ 0 := by
  have := htr ψ hR ψt hRt
  simp only [deviation, onPath, indicator_of_notMem hP, indicator_of_mem hPt] at this
  exact (le_max_right _ _).trans this

lemma off_A {ψ : Posterior} (hR : ψ ∈ realizable τ) (hm : ψ ∈ P → meanPayoff E.u ψ ≤ 0) :
    onPath (meanPayoff E.u) (acceptProb E) P ψ = 0 := by
  by_cases hP : ψ ∈ P
  · have h1 := tr2 E htr hR hP
    have h2 := hm hP
    have h3 := q_nonneg E ψ
    simp only [onPath, indicator_of_mem hP]
    nlinarith
  · simp [onPath, indicator_of_notMem hP]

end trust


/-- the uninformative outcome with no proposals. -/
lemma trivial_outcome :
    ∃ τ' P', E.IsFeasibleOutcome τ' P' ∧ IsBinary τ' ∧ (P' ∩ realizable τ').encard ≤ 1 ∧
      E.value τ' P' = 0 := by
  have := hE.G_prob
  let ψG : Posterior := ⟨E.G, hE.G_prob⟩
  refine ⟨Measure.dirac ψG, ∅, ⟨⟨inferInstance, fun B _ => ?_⟩, MeasurableSet.empty, ?_⟩, ?_, ?_, ?_⟩
  · rw [integral_dirac]; rfl
  · intro ψ _ ψt _
    simp [deviation, onPath]
  · have h := two_supp 1 0 ψG ψG
    simp only [one_smul, zero_smul, add_zero, insert_eq_of_mem, mem_singleton_iff] at h
    unfold IsBinary
    calc (realizable (Measure.dirac ψG)).encard ≤ ({ψG} : Set Posterior).encard :=
          Set.encard_le_encard h
      _ = 1 := Set.encard_singleton _
      _ ≤ 2 := by norm_num
  · simp
  · simp [Env.value, valueWith, onPath]


omit hE in
lemma int_abs_le (ψ : Posterior) {f : ℝ → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂(ψ : Measure ℝ)| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := (ψ : Measure ℝ)) (f := f) (C := C)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  simpa [Real.norm_eq_abs] using this

omit hE in
lemma npool_default (τ : Measure Posterior) [IsFiniteMeasure τ] {S : Set Posterior} (d : Posterior)
    (h : τ S = 0) : npool τ S d = d := by simp [npool, h]

theorem t1_core (τ : Measure Posterior) (P : Set Posterior) (h : E.IsFeasibleOutcome τ P) :
    ∃ τ' P', E.IsFeasibleOutcome τ' P' ∧ IsBinary τ' ∧ (P' ∩ realizable τ').encard ≤ 1 ∧
      E.value τ P ≤ E.value τ' P' := by
  obtain ⟨hτ, hP, htr⟩ := h
  have := hτ.1
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨Cu, hCu0, hCu⟩ := Cu_spec E hE
  have hut : Measurable (stateSpace.indicator E.u) := hE.u_meas.indicator measurableSet_Icc
  have hutb : ∀ x, |stateSpace.indicator E.u x| ≤ Cu := ind_bdd hCu0 hCu
  set mt : Posterior → ℝ := fun ψ => ∫ x, stateSpace.indicator E.u x ∂(ψ : Measure ℝ) with hmt_def
  have hmt : Measurable mt := meas_int hut hutb
  have hmti : Integrable mt τ := Integrable.of_bound hmt.aestronglyMeasurable Cu
    (ae_of_all _ fun ψ => by rw [Real.norm_eq_abs]; exact int_abs_le ψ hutb)
  have hΘc : MeasurableSet (stateSpaceᶜ : Set ℝ) := measurableSet_Icc.compl
  set A : Set Posterior := P ∩ {ψ | 0 < mt ψ} ∩ {ψ : Posterior | (ψ : Measure ℝ) stateSpaceᶜ = 0}
    with hA_def
  have hA : MeasurableSet A := (hP.inter (measurableSet_lt measurable_const hmt)).inter
    (meas_eval hΘc (measurableSet_singleton 0))
  have hm_eq : ∀ ψ : Posterior, (ψ : Measure ℝ) stateSpaceᶜ = 0 → meanPayoff E.u ψ = mt ψ :=
    fun ψ hψ => int_ind ψ hψ E.u
  have hgood : ∀ᵐ ψ ∂τ, ψ ∈ realizable τ ∧ (ψ : Measure ℝ) stateSpaceᶜ = 0 :=
    (realizable_ae τ).and (ae_post_Θ hτ hE.G_supp)
  have hoff : ∀ ψ, ψ ∈ realizable τ → (ψ : Measure ℝ) stateSpaceᶜ = 0 → ψ ∉ A →
      onPath (meanPayoff E.u) (acceptProb E) P ψ = 0 := by
    intro ψ hR hΘ hnA
    apply off_A E htr hR
    intro hPψ; rw [hm_eq ψ hΘ]; by_contra hc; push Not at hc; exact hnA ⟨⟨hPψ, hc⟩, hΘ⟩
  obtain ⟨τ0, P0, h0f, h0b, h0e, h0v⟩ := trivial_outcome E hE
  by_cases hmain : ∃ ψs ∈ A, ψs ∈ realizable τ ∧ 0 < acceptProb E ψs ∧ τ A ≠ 0
  swap
  · refine ⟨τ0, P0, h0f, h0b, h0e, ?_⟩
    rw [h0v]
    have : E.value τ P = 0 := by
      unfold Env.value valueWith
      by_cases hτA : τ A = 0
      · apply integral_eq_zero_of_ae
        have hAc : ∀ᵐ ψ ∂τ, ψ ∉ A := measure_eq_zero_iff_ae_notMem.mp hτA
        filter_upwards [hgood, hAc] with ψ hg hnA
        exact hoff ψ hg.1 hg.2 hnA
      · apply integral_eq_zero_of_ae
        filter_upwards [hgood] with ψ hg
        by_cases hψA : ψ ∈ A
        · have hq0 : acceptProb E ψ = 0 := by
            by_contra hq
            exact hmain ⟨ψ, hψA, hg.1, lt_of_le_of_ne (q_nonneg E ψ) (Ne.symm hq), hτA⟩
          simp [onPath, indicator_of_mem hψA.1.1, hq0]
        · exact hoff ψ hg.1 hg.2 hψA
    rw [this]
  obtain ⟨ψs, hψsA, hψsR, hqs, hτA⟩ := hmain
  have hqc : ∀ ψ ∈ A, ψ ∈ realizable τ → acceptProb E ψ = acceptProb E ψs := by
    intro ψ hψA hψR
    have m1 : 0 < meanPayoff E.u ψ := by rw [hm_eq ψ hψA.2]; exact hψA.1.2
    have m2 : 0 < meanPayoff E.u ψs := by rw [hm_eq ψs hψsA.2]; exact hψsA.1.2
    exact le_antisymm (tr3 E htr hψsR hψsA.1.1 m2 hψR hψA.1.1)
      (tr3 E htr hψR hψA.1.1 m1 hψsR hψsA.1.1)
  have hmoff : ∀ ψ, ψ ∈ realizable τ → (ψ : Measure ℝ) stateSpaceᶜ = 0 → ψ ∉ A → mt ψ ≤ 0 := by
    intro ψ hR hΘ hnA
    by_cases hPψ : ψ ∈ P
    · by_contra hc; push Not at hc; exact hnA ⟨⟨hPψ, hc⟩, hΘ⟩
    · have := tr4 E htr hR hPψ hψsR hψsA.1.1
      rw [hm_eq ψ hΘ] at this
      by_contra hc; push Not at hc; nlinarith
  have hval : E.value τ P = acceptProb E ψs * ∫ ψ in A, mt ψ ∂τ := by
    unfold Env.value valueWith
    rw [← integral_const_mul, ← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [hgood] with ψ hg
    by_cases hψA : ψ ∈ A
    · rw [indicator_of_mem hψA]
      simp only [onPath, indicator_of_mem hψA.1.1]
      rw [hqc ψ hψA hg.1, hm_eq ψ hg.2]; ring
    · rw [indicator_of_notMem hψA]; exact hoff ψ hg.1 hg.2 hψA
  set ψ1 := npool τ A ψs with hψ1_def
  set ψ0 := npool τ Aᶜ ψ1 with hψ0_def
  have hψ1Θ : (ψ1 : Measure ℝ) stateSpaceᶜ = 0 := npool_null τ hτ _ hτA hE.G_supp
  have hτAr : 0 < τ.real A := ENNReal.toReal_pos hτA (measure_ne_top _ _)
  have hmψ1 : meanPayoff E.u ψ1 = (τ.real A)⁻¹ * ∫ ψ in A, mt ψ ∂τ := by
    rw [hm_eq ψ1 hψ1Θ]; exact npool_int τ ψs hτA hut hutb
  have hIA : 0 < ∫ ψ in A, mt ψ ∂τ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hmti.integrableOn]
    · exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hτA)
        (measure_mono fun ψ hψ => ⟨hψ.1.2.ne', hψ⟩)
    · filter_upwards [ae_restrict_mem hA] with ψ hψ using hψ.1.2.le
  have hm1pos : 0 < meanPayoff E.u ψ1 := by rw [hmψ1]; positivity
  -- acceptance
  set L : Set ℝ := {l | l ∈ E.Λ ∧ ∀ ψ ∈ A, ψ ∈ realizable τ → 0 ≤ agentGain E.v l ψ} with hL_def
  have hL : acceptProb E ψs ≤ E.F.real L := by
    refine UCAcc.upset_mass (F := E.F) (L := L) hE.F_supp (fun l hl => hl.1)
      (fun l hl l' hl' hle => ⟨hl', fun ψ hψA hψR =>
        acc_up E hE ψ hψA.2 hl.1 hl' hle (hl.2 ψ hψA hψR)⟩)
      (measureReal_mono (fun l hl => hl.1) (measure_ne_top _ _)) ?_
    intro x hx
    have hxL : ¬ ∀ ψ ∈ A, ψ ∈ realizable τ → 0 ≤ agentGain E.v x ψ := fun h => hx.2 ⟨hx.1, h⟩
    push Not at hxL
    obtain ⟨ψ, hψA, hψR, hneg⟩ := hxL
    rw [← hqc ψ hψA hψR]
    refine measureReal_mono (fun l hl => ?_) (measure_ne_top _ _)
    by_contra hlx
    exact absurd (acc_up E hE ψ hψA.2 hl.1 hx.1 (not_lt.mp hlx) hl.2) (not_le.mpr hneg)
  have hLacc : L ⊆ {l | l ∈ E.Λ ∧ 0 ≤ agentGain E.v l ψ1} := by
    intro l hl
    refine ⟨hl.1, ?_⟩
    obtain ⟨Cv, hCv0, hCv⟩ := Cv_spec E hE
    unfold agentGain
    rw [int_ind ψ1 hψ1Θ, npool_int τ ψs hτA (f := stateSpace.indicator (fun θ => E.v θ l))
      ((vl_meas E hE l).indicator measurableSet_Icc)
      (ind_bdd hCv0 fun θ hθ => hCv θ hθ l hl.1)]
    apply mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
    apply setIntegral_nonneg_of_ae_restrict
    filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hA] with ψ hg hψA
    rw [← int_ind ψ hg.2]; exact hl.2 ψ hψA hg.1
  have hq1 : acceptProb E ψs ≤ acceptProb E ψ1 :=
    hL.trans (measureReal_mono hLacc (measure_ne_top _ _))
  have hm0 : τ Aᶜ ≠ 0 → meanPayoff E.u ψ0 ≤ 0 := by
    intro h
    have hψ0Θ : (ψ0 : Measure ℝ) stateSpaceᶜ = 0 := npool_null τ hτ ψ1 h hE.G_supp
    rw [hm_eq ψ0 hψ0Θ, hmt_def]
    simp only
    rw [npool_int τ ψ1 h hut hutb]
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr measureReal_nonneg)
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hA.compl] with ψ hg hψ
    exact hmoff ψ hg.1 hg.2 hψ
  -- the new outcome
  refine ⟨(τ A) • Measure.dirac ψ1 + (τ Aᶜ) • Measure.dirac ψ0, {ψ1}, ⟨⟨IsProbabilityMeasure.mk ?_, fun B hB => ?_⟩,
    measurableSet_singleton _, ?_⟩, ?_, ?_, ?_⟩
  · simp [Measure.add_apply, measure_add_measure_compl hA]
  · rw [two_int (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def, ← measureReal_def,
      npool_real τ ψs hτA B]
    have h2 : τ.real Aᶜ * (ψ0 : Measure ℝ).real B = (pool τ Aᶜ).real B := by
      by_cases h : τ Aᶜ = 0
      · have hp : pool τ Aᶜ = 0 := by
          rw [← Measure.measure_univ_eq_zero, pool_univ]; exact h
        rw [hp, measureReal_def, h]; simp
      · exact npool_real τ ψ1 h B
    rw [h2, ← pool_eq_G hτ, ← pool_add τ hA, measureReal_def, measureReal_def, measureReal_def,
      Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  · intro ψ hψ ψt _
    have hψ' := two_supp _ _ ψ1 ψ0 hψ
    have hind : ({ψ1} : Set Posterior).indicator (acceptProb E) ψt ≤ acceptProb E ψ1 := by
      by_cases ht : ψt = ψ1
      · rw [ht, indicator_of_mem (mem_singleton _)]
      · rw [indicator_of_notMem (show ψt ∉ ({ψ1} : Set Posterior) from ht)]; exact q_nonneg E _
    have hind0 : 0 ≤ ({ψ1} : Set Posterior).indicator (acceptProb E) ψt :=
      indicator_nonneg (fun _ _ => q_nonneg E _) _
    by_cases h1 : ψ = ψ1
    · rw [h1]
      simp only [deviation, onPath, indicator_of_mem (mem_singleton ψ1)]
      exact max_le (mul_nonneg hm1pos.le (q_nonneg E _))
        (mul_le_mul_of_nonneg_left hind hm1pos.le)
    · have h0 : ψ = ψ0 := by
        rcases hψ' with h | h
        · exact absurd h h1
        · exact h
      have hc : τ Aᶜ ≠ 0 := by
        intro hc; apply h1; rw [h0, hψ0_def, npool_default τ ψ1 hc]
      simp only [deviation, onPath, indicator_of_notMem (show ψ ∉ ({ψ1} : Set Posterior) from h1)]
      rw [h0]
      exact max_le le_rfl (mul_nonpos_of_nonpos_of_nonneg (hm0 hc) hind0)
  · unfold IsBinary
    calc (realizable _).encard ≤ ({ψ1, ψ0} : Set Posterior).encard :=
          Set.encard_le_encard (two_supp _ _ _ _)
      _ ≤ ({ψ0} : Set Posterior).encard + 1 := Set.encard_insert_le _ _
      _ = 2 := by rw [Set.encard_singleton]; rfl
  · calc (({ψ1} : Set Posterior) ∩ _).encard ≤ ({ψ1} : Set Posterior).encard :=
          Set.encard_le_encard inter_subset_left
      _ = 1 := Set.encard_singleton _
  · rw [hval]
    unfold Env.value valueWith
    rw [two_int (measure_ne_top _ _) (measure_ne_top _ _)]
    have hp1 : onPath (meanPayoff E.u) (acceptProb E) {ψ1} ψ1 =
        meanPayoff E.u ψ1 * acceptProb E ψ1 := by
      simp [onPath]
    have hp0 : 0 ≤ onPath (meanPayoff E.u) (acceptProb E) {ψ1} ψ0 := by
      by_cases h : ψ0 = ψ1
      · rw [h, hp1]; exact mul_nonneg hm1pos.le (q_nonneg E _)
      · simp [onPath, h]
    rw [hp1, ← measureReal_def, ← measureReal_def]
    have e1 : τ.real A * meanPayoff E.u ψ1 = ∫ ψ in A, mt ψ ∂τ := by
      rw [hmψ1]; field_simp
    have k1 : τ.real A * (meanPayoff E.u ψ1 * acceptProb E ψ1) =
        (∫ ψ in A, mt ψ ∂τ) * acceptProb E ψ1 := by rw [← e1]; ring
    have k2 := mul_le_mul_of_nonneg_left hq1 hIA.le
    have k3 := mul_nonneg (measureReal_nonneg (μ := τ) (s := Aᶜ)) hp0
    rw [k1]; nlinarith

end T1
end UnanimousConsent

namespace UnanimousConsent
namespace T2
open PostLib T1

lemma seq_exists (S : Set ℝ) (hne : S.Nonempty) :
    ∃ l : ℕ → ℝ, Antitone l ∧ (∀ n, l n ∈ S) ∧ ∀ x ∈ S, ∃ n, l n ≤ x := by
  have hy : ∃ y : ℕ → ℝ, (∀ n, y n ∈ S) ∧ ∀ x ∈ S, ∃ n, y n ≤ x := by
    by_cases hb : BddBelow S
    · by_cases hs : sInf S ∈ S
      · exact ⟨fun _ => sInf S, fun _ => hs, fun x hx => ⟨0, csInf_le hb hx⟩⟩
      · have hex : ∀ n : ℕ, ∃ y ∈ S, y < sInf S + 1 / ((n:ℝ) + 1) := fun n =>
          exists_lt_of_csInf_lt hne (by have : (0:ℝ) < 1 / ((n:ℝ)+1) := by positivity
                                        linarith)
        choose y hyS hylt using hex
        refine ⟨y, hyS, fun x hx => ?_⟩
        have hgt : sInf S < x := lt_of_le_of_ne (csInf_le hb hx) (fun h => hs (h ▸ hx))
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        exact ⟨n, by linarith [hylt n]⟩
    · have hex : ∀ n : ℕ, ∃ y ∈ S, y ≤ -(n:ℝ) := by
        intro n; by_contra h; push Not at h
        exact hb ⟨-(n:ℝ), fun y hy => (h y hy).le⟩
      choose y hyS hyle using hex
      refine ⟨y, hyS, fun x _ => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (-x)
      exact ⟨n, by linarith [hyle n]⟩
  obtain ⟨y, hyS, hyx⟩ := hy
  let l : ℕ → ℝ := fun n => Nat.rec (y 0) (fun k lk => min lk (y (k+1))) n
  have hl0 : l 0 = y 0 := rfl
  have hls : ∀ n, l (n+1) = min (l n) (y (n+1)) := fun n => rfl
  refine ⟨l, antitone_nat_of_succ_le fun n => by rw [hls]; exact min_le_left _ _, ?_, ?_⟩
  · intro n; induction n with
    | zero => rw [hl0]; exact hyS 0
    | succ k ih => rw [hls]; rcases min_choice (l k) (y (k+1)) with h | h <;> rw [h]
                   · exact ih
                   · exact hyS _
  · intro x hx
    obtain ⟨n, hn⟩ := hyx x hx
    refine ⟨n, le_trans ?_ hn⟩
    cases n with
    | zero => rw [hl0]
    | succ k => rw [hls]; exact min_le_right _ _


variable (E : Env) (hE : E.Standing)
include hE

lemma vt_bdd : ∃ C, 0 ≤ C ∧ ∀ l ∈ E.Λ, ∀ x, |stateSpace.indicator (fun θ => E.v θ l) x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := Cv_spec E hE
  exact ⟨C, hC0, fun l hl => ind_bdd hC0 fun θ hθ => hC θ hθ l hl⟩

lemma vt_mono {l l' : ℝ} (hl : l ∈ E.Λ) (hl' : l' ∈ E.Λ) (hle : l ≤ l') (x : ℝ) :
    stateSpace.indicator (fun θ => E.v θ l) x ≤ stateSpace.indicator (fun θ => E.v θ l') x := by
  by_cases hx : x ∈ stateSpace
  · simp only [indicator_of_mem hx]
    exact (hE.v_strictMono x hx).monotoneOn hl hl' hle
  · simp [indicator_of_notMem hx]

/-- the limiting constraint function for an acceptance set `S`. -/
lemma w_exists (S : Set ℝ) (hS : S ⊆ E.Λ) (hne : S.Nonempty) :
    ∃ w : ℝ → ℝ, Measurable w ∧ (∃ C, ∀ x, |w x| ≤ C) ∧
      (∀ l ∈ S, ∀ θ ∈ stateSpace, w θ ≤ E.v θ l) ∧
      ∀ ν : Measure ℝ, IsFiniteMeasure ν →
        (∀ l ∈ S, 0 ≤ ∫ x, stateSpace.indicator (fun θ => E.v θ l) x ∂ν) →
        0 ≤ ∫ x, w x ∂ν := by
  obtain ⟨C, hC0, hC⟩ := vt_bdd E hE
  obtain ⟨l, hanti, hlS, hlx⟩ := seq_exists S hne
  let vt : ℕ → ℝ → ℝ := fun n x => stateSpace.indicator (fun θ => E.v θ (l n)) x
  have hb : ∀ n x, |vt n x| ≤ C := fun n x => hC (l n) (hS (hlS n)) x
  have hbdd : ∀ x, BddBelow (range fun n => vt n x) :=
    fun x => ⟨-C, by rintro _ ⟨n, rfl⟩; linarith [(abs_le.mp (hb n x)).1]⟩
  have hvanti : ∀ x, Antitone fun n => vt n x := fun x a b hab =>
    vt_mono E hE (hS (hlS b)) (hS (hlS a)) (hanti hab) x
  refine ⟨fun x => ⨅ n, vt n x, ?_, ⟨C, fun x => ?_⟩, ?_, ?_⟩
  · exact Measurable.iInf fun n => (vl_meas E hE (l n)).indicator measurableSet_Icc
  · rw [abs_le]; constructor
    · exact le_ciInf fun n => (abs_le.mp (hb n x)).1
    · exact (ciInf_le (hbdd x) 0).trans (abs_le.mp (hb 0 x)).2
  · intro l' hl' θ hθ
    obtain ⟨n, hn⟩ := hlx l' hl'
    calc (⨅ n, vt n θ) ≤ vt n θ := ciInf_le (hbdd θ) n
      _ = E.v θ (l n) := by simp only [vt, indicator_of_mem hθ]
      _ ≤ E.v θ l' := (hE.v_strictMono θ hθ).monotoneOn (hS (hlS n)) (hS hl') hn
  · intro ν _ hν
    have hlim : Tendsto (fun n => ∫ x, vt n x ∂ν) atTop (𝓝 (∫ x, (⨅ n, vt n x) ∂ν)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => C)
      · exact fun n => ((vl_meas E hE (l n)).indicator measurableSet_Icc).aestronglyMeasurable
      · exact integrable_const C
      · intro n; exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb n x
      · exact ae_of_all _ fun x => tendsto_atTop_ciInf (hvanti x) (hbdd x)
    exact ge_of_tendsto' hlim fun n => hν (l n) (hlS n)

lemma G_atom' (x : ℝ) : E.G.restrict stateSpace {x} = 0 := by
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null inter_subset_left (hE.G_density (Real.volume_singleton))

lemma intOn_bdd {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ θ ∈ stateSpace, |φ θ| ≤ C)
    {R : Set ℝ} (hR : MeasurableSet R) (hRs : R ⊆ stateSpace) : IntegrableOn φ R E.G := by
  have := hE.G_prob
  refine Integrable.of_bound hφ.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hR] with θ hθ
  rw [Real.norm_eq_abs]; exact hC θ (hRs hθ)

/-- From a sub-measure of the prior to a set (Neyman–Pearson domination). -/
lemma nu_to_set {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν ≤ E.G) {g : ℝ → ℝ}
    (hg : Measurable g) {Cg : ℝ} (hgb : ∀ x, |g x| ≤ Cg) :
    ∃ R, MeasurableSet R ∧ R ⊆ stateSpace ∧
      ∫ x, stateSpace.indicator E.u x ∂ν ≤ ∫ x in R, E.u x ∂E.G ∧
      ∫ x, g x ∂ν ≤ ∫ x in R, g x ∂E.G := by
  have := hE.G_prob
  obtain ⟨Cu, hCu0, hCu⟩ := Cu_spec E hE
  set μ := E.G.restrict stateSpace
  have hΘ : MeasurableSet stateSpace := measurableSet_Icc
  have hνΘ : ν stateSpaceᶜ = 0 :=
    le_antisymm ((Measure.le_iff'.mp hν _).trans hE.G_supp.le) zero_le
  have hνμ : ν ≤ μ := by
    have : ν.restrict stateSpace = ν := Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]; exact hνΘ)
    rw [← this]; exact Measure.restrict_mono subset_rfl hν
  set f := stateSpace.indicator E.u
  have hf : Measurable f := hE.u_meas.indicator hΘ
  have hfb : ∀ x, |f x| ≤ Cu := ind_bdd hCu0 hCu
  set g' := stateSpace.indicator g
  have hg' : Measurable g' := hg.indicator hΘ
  have hg'b : ∀ x, |g' x| ≤ Cg := fun x => by
    by_cases hx : x ∈ stateSpace
    · simp only [g', indicator_of_mem hx]; exact hgb x
    · simp only [g', indicator_of_notMem hx, abs_zero]; exact (abs_nonneg _).trans (hgb x)
  have hgg' : ∫ x, g x ∂ν = ∫ x, g' x ∂ν := by
    apply integral_congr_ae
    filter_upwards [(show ∀ᵐ x ∂ν, x ∈ stateSpace by rw [ae_iff]; exact hνΘ)] with x hx
    simp [g', indicator_of_mem hx]
  have ibdd : ∀ {m : Measure ℝ} [IsFiniteMeasure m] {h : ℝ → ℝ} (_ : Measurable h) {C : ℝ}
      (_ : ∀ x, |h x| ≤ C), Integrable h m := fun {m} _ {h} hh {C} hb =>
    Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hb x)
  have h1 : ∀ c, 0 ≤ c → (∫ x, f x ∂ν) + c * (∫ x, g x ∂ν) ≤
      ∫ x, max (f x + c * g' x) 0 ∂μ := by
    intro c _
    have hfi := ibdd (m := ν) hf hfb
    have hgi := ibdd (m := ν) hg' hg'b
    have hpi : Integrable (fun x => max (f x + c * g' x) 0) ν := (hfi.add (hgi.const_mul c)).pos_part
    have hpμ : Integrable (fun x => max (f x + c * g' x) 0) μ :=
      ((ibdd (m := μ) hf hfb).add ((ibdd (m := μ) hg' hg'b).const_mul c)).pos_part
    rw [hgg', ← integral_const_mul, ← integral_add hfi (hgi.const_mul c)]
    calc ∫ x, (f x + c * g' x) ∂ν ≤ ∫ x, max (f x + c * g' x) 0 ∂ν :=
          integral_mono (hfi.add (hgi.const_mul c)) hpi fun x => le_max_left _ _
      _ ≤ ∫ x, max (f x + c * g' x) 0 ∂μ :=
          integral_mono_measure hνμ (ae_of_all _ fun x => le_max_right _ _) hpμ
  have h2 : ∫ x, g x ∂ν ≤ ∫ x, max (g' x) 0 ∂μ := by
    rw [hgg']
    calc ∫ x, g' x ∂ν ≤ ∫ x, max (g' x) 0 ∂ν :=
          integral_mono (ibdd hg' hg'b) (ibdd hg' hg'b).pos_part fun x => le_max_left _ _
      _ ≤ ∫ x, max (g' x) 0 ∂μ :=
          integral_mono_measure hνμ (ae_of_all _ fun x => le_max_right _ _)
            (ibdd (m := μ) hg' hg'b).pos_part
  have hsupp : μ (Icc (-1 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl]; simp [stateSpace]
  obtain ⟨R0, hR0, hRf, hRg⟩ := UCNP.np_domination (G_atom' E hE) hsupp
    (ibdd (m := μ) hf hfb) (ibdd (m := μ) hg' hg'b) hf hg' h1 h2
  refine ⟨R0 ∩ stateSpace, hR0.inter hΘ, inter_subset_right, ?_, ?_⟩
  · refine hRf.trans (le_of_eq ?_)
    rw [Measure.restrict_restrict hR0]
    apply setIntegral_congr_fun (hR0.inter hΘ)
    intro x hx; simp [f, indicator_of_mem hx.2]
  · refine hRg.trans (le_of_eq ?_)
    rw [Measure.restrict_restrict hR0]
    apply setIntegral_congr_fun (hR0.inter hΘ)
    intro x hx; simp [g', indicator_of_mem hx.2]


lemma int_Θ_ind : ∫ x in stateSpace, E.u x ∂E.G = ∫ x, stateSpace.indicator E.u x ∂E.G :=
  (integral_indicator measurableSet_Icc).symm

/-- from a sub-measure with an acceptance set to a feasible proposal set. -/
lemma measure_to_set {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν ≤ E.G) (S : Set ℝ)
    (hS : S ⊆ E.Λ) (hne : S.Nonempty)
    (hSν : ∀ l ∈ S, 0 ≤ ∫ x, stateSpace.indicator (fun θ => E.v θ l) x ∂ν)
    (ha0 : 0 ≤ ∫ x, stateSpace.indicator E.u x ∂ν)
    (haΘ : ∫ x in stateSpace, E.u x ∂E.G ≤ ∫ x, stateSpace.indicator E.u x ∂ν) :
    ∃ R, E.PStarFeasible R ∧
      (∫ x, stateSpace.indicator E.u x ∂ν) * E.F.real S ≤ E.J R := by
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨w, hwm, ⟨Cw, hCw⟩, hwv, hwν⟩ := w_exists E hE S hS hne
  obtain ⟨R, hR, hRs, hRu, hRw⟩ := nu_to_set E hE hν hwm hCw
  obtain ⟨Cu, hCu0, hCu⟩ := Cu_spec E hE
  obtain ⟨Cv, hCv0, hCv⟩ := Cv_spec E hE
  have hw0 := hwν ν inferInstance hSν
  have hacc : S ⊆ {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in R, E.v θ l ∂E.G} := by
    intro l hl
    refine ⟨hS hl, le_trans (hw0.trans hRw) ?_⟩
    apply setIntegral_mono_on
      (Integrable.of_bound hwm.aestronglyMeasurable Cw (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact hCw x))
      (intOn_bdd E hE (vl_meas E hE l) (fun θ hθ => hCv θ hθ l (hS hl)) hR hRs) hR
    intro θ hθ; exact hwv l hl θ (hRs hθ)
  refine ⟨R, ⟨hR, hRs, fun _ => ?_⟩, ?_⟩
  · rw [setIntegral_sdiff hR (intOn_bdd E hE hE.u_meas hCu
      (show MeasurableSet stateSpace from measurableSet_Icc) subset_rfl) hRs]
    linarith
  · unfold Env.J
    exact mul_le_mul hRu (measureReal_mono hacc (measure_ne_top _ _)) measureReal_nonneg
      (ha0.trans hRu)

/-- every feasible outcome is dominated by a feasible proposal set. -/
theorem t2_bound (τ : Measure Posterior) (P : Set Posterior) (h : E.IsFeasibleOutcome τ P) :
    ∃ R, E.PStarFeasible R ∧ E.value τ P ≤ E.J R := by
  obtain ⟨hτ, hP, htr⟩ := h
  have := hτ.1
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨Cu, hCu0, hCu⟩ := Cu_spec E hE
  have hut : Measurable (stateSpace.indicator E.u) := hE.u_meas.indicator measurableSet_Icc
  have hutb : ∀ x, |stateSpace.indicator E.u x| ≤ Cu := ind_bdd hCu0 hCu
  set mt : Posterior → ℝ := fun ψ => ∫ x, stateSpace.indicator E.u x ∂(ψ : Measure ℝ) with hmt_def
  have hmt : Measurable mt := meas_int hut hutb
  have hmti : Integrable mt τ := Integrable.of_bound hmt.aestronglyMeasurable Cu
    (ae_of_all _ fun ψ => by rw [Real.norm_eq_abs]; exact int_abs_le ψ hutb)
  have hΘc : MeasurableSet (stateSpaceᶜ : Set ℝ) := measurableSet_Icc.compl
  set A : Set Posterior := P ∩ {ψ | 0 < mt ψ} ∩ {ψ : Posterior | (ψ : Measure ℝ) stateSpaceᶜ = 0}
    with hA_def
  have hA : MeasurableSet A := (hP.inter (measurableSet_lt measurable_const hmt)).inter
    (meas_eval hΘc (measurableSet_singleton 0))
  have hm_eq : ∀ ψ : Posterior, (ψ : Measure ℝ) stateSpaceᶜ = 0 → meanPayoff E.u ψ = mt ψ :=
    fun ψ hψ => int_ind ψ hψ E.u
  have hgood : ∀ᵐ ψ ∂τ, ψ ∈ realizable τ ∧ (ψ : Measure ℝ) stateSpaceᶜ = 0 :=
    (realizable_ae τ).and (ae_post_Θ hτ hE.G_supp)
  have hoff : ∀ ψ, ψ ∈ realizable τ → (ψ : Measure ℝ) stateSpaceᶜ = 0 → ψ ∉ A →
      onPath (meanPayoff E.u) (acceptProb E) P ψ = 0 := by
    intro ψ hR hΘ hnA
    apply off_A E htr hR
    intro hPψ; rw [hm_eq ψ hΘ]; by_contra hc; push Not at hc; exact hnA ⟨⟨hPψ, hc⟩, hΘ⟩
  have hJ0 : E.J ∅ = 0 := by simp [Env.J]
  have hF0 : E.PStarFeasible ∅ := ⟨MeasurableSet.empty, empty_subset _, fun h => absurd rfl h⟩
  by_cases hmain : ∃ ψs ∈ A, ψs ∈ realizable τ ∧ 0 < acceptProb E ψs ∧ τ A ≠ 0
  swap
  · refine ⟨∅, hF0, ?_⟩
    rw [hJ0]
    have : E.value τ P = 0 := by
      unfold Env.value valueWith
      by_cases hτA : τ A = 0
      · apply integral_eq_zero_of_ae
        have hAc : ∀ᵐ ψ ∂τ, ψ ∉ A := measure_eq_zero_iff_ae_notMem.mp hτA
        filter_upwards [hgood, hAc] with ψ hg hnA
        exact hoff ψ hg.1 hg.2 hnA
      · apply integral_eq_zero_of_ae
        filter_upwards [hgood] with ψ hg
        by_cases hψA : ψ ∈ A
        · have hq0 : acceptProb E ψ = 0 := by
            by_contra hq
            exact hmain ⟨ψ, hψA, hg.1, lt_of_le_of_ne (q_nonneg E ψ) (Ne.symm hq), hτA⟩
          simp [onPath, indicator_of_mem hψA.1.1, hq0]
        · exact hoff ψ hg.1 hg.2 hψA
    rw [this]
  obtain ⟨ψs, hψsA, hψsR, hqs, hτA⟩ := hmain
  have hqc : ∀ ψ ∈ A, ψ ∈ realizable τ → acceptProb E ψ = acceptProb E ψs := by
    intro ψ hψA hψR
    have m1 : 0 < meanPayoff E.u ψ := by rw [hm_eq ψ hψA.2]; exact hψA.1.2
    have m2 : 0 < meanPayoff E.u ψs := by rw [hm_eq ψs hψsA.2]; exact hψsA.1.2
    exact le_antisymm (tr3 E htr hψsR hψsA.1.1 m2 hψR hψA.1.1)
      (tr3 E htr hψR hψA.1.1 m1 hψsR hψsA.1.1)
  have hmoff : ∀ ψ, ψ ∈ realizable τ → (ψ : Measure ℝ) stateSpaceᶜ = 0 → ψ ∉ A → mt ψ ≤ 0 := by
    intro ψ hR hΘ hnA
    by_cases hPψ : ψ ∈ P
    · by_contra hc; push Not at hc; exact hnA ⟨⟨hPψ, hc⟩, hΘ⟩
    · have := tr4 E htr hR hPψ hψsR hψsA.1.1
      rw [hm_eq ψ hΘ] at this
      by_contra hc; push Not at hc; nlinarith
  have hval : E.value τ P = acceptProb E ψs * ∫ ψ in A, mt ψ ∂τ := by
    unfold Env.value valueWith
    rw [← integral_const_mul, ← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [hgood] with ψ hg
    by_cases hψA : ψ ∈ A
    · rw [indicator_of_mem hψA]
      simp only [onPath, indicator_of_mem hψA.1.1]
      rw [hqc ψ hψA hg.1, hm_eq ψ hg.2]; ring
    · rw [indicator_of_notMem hψA]; exact hoff ψ hg.1 hg.2 hψA
  have hIA : 0 < ∫ ψ in A, mt ψ ∂τ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hmti.integrableOn]
    · exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hτA)
        (measure_mono fun ψ hψ => ⟨hψ.1.2.ne', hψ⟩)
    · filter_upwards [ae_restrict_mem hA] with ψ hψ using hψ.1.2.le
  set L : Set ℝ := {l | l ∈ E.Λ ∧ ∀ ψ ∈ A, ψ ∈ realizable τ → 0 ≤ agentGain E.v l ψ} with hL_def
  have hL : acceptProb E ψs ≤ E.F.real L := by
    refine UCAcc.upset_mass (F := E.F) (L := L) hE.F_supp (fun l hl => hl.1)
      (fun l hl l' hl' hle => ⟨hl', fun ψ hψA hψR =>
        acc_up E hE ψ hψA.2 hl.1 hl' hle (hl.2 ψ hψA hψR)⟩)
      (measureReal_mono (fun l hl => hl.1) (measure_ne_top _ _)) ?_
    intro x hx
    have hxL : ¬ ∀ ψ ∈ A, ψ ∈ realizable τ → 0 ≤ agentGain E.v x ψ := fun h => hx.2 ⟨hx.1, h⟩
    push Not at hxL
    obtain ⟨ψ, hψA, hψR, hneg⟩ := hxL
    rw [← hqc ψ hψA hψR]
    refine measureReal_mono (fun l hl => ?_) (measure_ne_top _ _)
    by_contra hlx
    exact absurd (acc_up E hE ψ hψA.2 hl.1 hx.1 (not_lt.mp hlx) hl.2) (not_le.mpr hneg)
  have hLne : L.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hL; simp at hL; linarith
  have hν : pool τ A ≤ E.G := (pool_le τ A).trans (pool_eq_G hτ).le
  have ha : ∫ x, stateSpace.indicator E.u x ∂(pool τ A) = ∫ ψ in A, mt ψ ∂τ :=
    pool_int τ A hut hutb
  have hSν : ∀ l ∈ L, 0 ≤ ∫ x, stateSpace.indicator (fun θ => E.v θ l) x ∂(pool τ A) := by
    intro l hl
    obtain ⟨Cv, hCv0, hCv⟩ := Cv_spec E hE
    rw [pool_int τ A (h := stateSpace.indicator (fun θ => E.v θ l))
      ((vl_meas E hE l).indicator measurableSet_Icc) (ind_bdd hCv0 fun θ hθ => hCv θ hθ l hl.1)]
    apply setIntegral_nonneg_of_ae_restrict
    filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hA] with ψ hg hψA
    rw [← int_ind ψ hg.2]; exact hl.2 ψ hψA hg.1
  have haΘ : ∫ x in stateSpace, E.u x ∂E.G ≤ ∫ x, stateSpace.indicator E.u x ∂(pool τ A) := by
    rw [int_Θ_ind E hE, ha, ← pool_eq_G hτ, pool_int τ univ hut hutb, Measure.restrict_univ,
      ← integral_add_compl hA hmti]
    have : ∫ ψ in Aᶜ, mt ψ ∂τ ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hA.compl] with ψ hg hψ
      exact hmoff ψ hg.1 hg.2 hψ
    linarith
  obtain ⟨R, hRf, hRJ⟩ := measure_to_set E hE hν L (fun l hl => hl.1) hLne hSν
    (ha ▸ hIA.le) haΘ
  refine ⟨R, hRf, ?_⟩
  rw [ha] at hRJ
  rw [hval]
  calc acceptProb E ψs * ∫ ψ in A, mt ψ ∂τ ≤ E.F.real L * ∫ ψ in A, mt ψ ∂τ :=
        mul_le_mul_of_nonneg_right hL hIA.le
    _ = (∫ ψ in A, mt ψ ∂τ) * E.F.real L := by ring
    _ ≤ E.J R := hRJ


omit hE in
lemma cp_coe (G : Measure ℝ) [IsProbabilityMeasure G] {A : Set ℝ} (h : G A ≠ 0) :
    (condPost G A : Measure ℝ) = (G A)⁻¹ • G.restrict A := by
  simp [condPost, h, ProbabilityTheory.cond]

omit hE in
lemma cp_real (G : Measure ℝ) [IsProbabilityMeasure G] (A : Set ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) : G.real A * (condPost G A : Measure ℝ).real B = G.real (B ∩ A) := by
  by_cases h : G A = 0
  · rw [measureReal_def, h, ENNReal.toReal_zero, zero_mul, measureReal_def,
      measure_mono_null inter_subset_right h, ENNReal.toReal_zero]
  · rw [cp_coe G h, measureReal_def, measureReal_def, Measure.smul_apply,
      Measure.restrict_apply hB, smul_eq_mul, ENNReal.toReal_mul, ← mul_assoc,
      ← ENNReal.toReal_mul, ENNReal.mul_inv_cancel h (measure_ne_top _ _), ENNReal.toReal_one,
      one_mul, measureReal_def]

omit hE in
lemma cp_int (G : Measure ℝ) [IsProbabilityMeasure G] {A : Set ℝ} (h : G A ≠ 0) (f : ℝ → ℝ) :
    ∫ x, f x ∂(condPost G A : Measure ℝ) = (G.real A)⁻¹ * ∫ x in A, f x ∂G := by
  rw [cp_coe G h, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]

lemma detTest_test {Θ₁ : Set ℝ} (hm : MeasurableSet Θ₁) (hs : Θ₁ ⊆ stateSpace) :
    IsTest E.G (detTest E.G Θ₁) := by
  have := hE.G_prob
  have hΘ : MeasurableSet stateSpace := measurableSet_Icc
  have hG1 : E.G stateSpace = 1 := (prob_compl_eq_zero_iff hΘ).mp hE.G_supp
  have hU : Θ₁ ∪ (stateSpace \ Θ₁) = stateSpace := union_diff_cancel hs
  refine ⟨⟨?_⟩, fun B hB => ?_⟩
  · simp only [detTest, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← measure_union disjoint_sdiff_right (hΘ.diff hm), hU, hG1]
  · unfold detTest
    rw [two_int (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def, ← measureReal_def,
      cp_real _ _ hB, cp_real _ _ hB, ← measureReal_union (disjoint_sdiff_right.mono
        inter_subset_right inter_subset_right) (hB.inter (hΘ.diff hm)), ← inter_union_distrib_left, hU]
    rw [measureReal_def, measureReal_def, measure_inter_conull hE.G_supp]


/-- the deterministic binary test of a (P*) solution is feasible with value `J`. -/
lemma detTest_outcome {Θ₁ : Set ℝ} (hsol : E.SolvesPStar Θ₁) :
    ∃ P ⊆ ({condPost E.G Θ₁} : Set Posterior),
      E.IsFeasibleOutcome (detTest E.G Θ₁) P ∧ E.value (detTest E.G Θ₁) P = E.J Θ₁ := by
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨⟨hm, hs, hic⟩, hopt⟩ := hsol
  have hT := detTest_test E hE hm hs
  have hΘ : MeasurableSet stateSpace := measurableSet_Icc
  set ψ1 := condPost E.G Θ₁
  set ψ0 := condPost E.G (stateSpace \ Θ₁)
  by_cases h1 : E.G Θ₁ = 0
  · refine ⟨∅, empty_subset _, ⟨hT, MeasurableSet.empty, ?_⟩, ?_⟩
    · intro ψ _ ψt _; simp [deviation, onPath]
    · have : ∫ x in Θ₁, E.u x ∂E.G = 0 := setIntegral_measure_zero _ h1
      simp [Env.value, valueWith, onPath, Env.J, this]
  have hJ0 : 0 ≤ E.J Θ₁ := by
    have := hopt ∅ ⟨MeasurableSet.empty, empty_subset _, fun h => absurd rfl h⟩
    simpa [Env.J] using this
  have hG1 : 0 < E.G.real Θ₁ := ENNReal.toReal_pos h1 (measure_ne_top _ _)
  have hm1 : meanPayoff E.u ψ1 = (E.G.real Θ₁)⁻¹ * ∫ x in Θ₁, E.u x ∂E.G := cp_int E.G h1 _
  have hq1 : acceptProb E ψ1 =
      E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} := by
    unfold acceptProb agentGain
    congr 1; ext l
    simp only [mem_setOf_eq]
    rw [cp_int E.G h1]
    constructor
    · rintro ⟨hl, h⟩; exact ⟨hl, nonneg_of_mul_nonneg_right (by linarith) (inv_pos.mpr hG1)⟩
    · rintro ⟨hl, h⟩; exact ⟨hl, mul_nonneg (inv_nonneg.mpr hG1.le) h⟩
  have hJ : E.J Θ₁ = E.G.real Θ₁ * (meanPayoff E.u ψ1 * acceptProb E ψ1) := by
    rw [hm1, hq1, Env.J]; field_simp
  have hmq : 0 ≤ meanPayoff E.u ψ1 * acceptProb E ψ1 := by
    rw [hJ] at hJ0; exact nonneg_of_mul_nonneg_right (by linarith) hG1
  have hval : ∀ P : Set Posterior, P = {ψ1} →
      E.value (detTest E.G Θ₁) P = E.J Θ₁ := by
    intro P hP
    unfold Env.value valueWith detTest
    rw [two_int (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def, ← measureReal_def,
      hJ, hP]
    have : E.G.real (stateSpace \ Θ₁) * onPath (meanPayoff E.u) (acceptProb E) {ψ1} ψ0 = 0 := by
      by_cases h0 : E.G (stateSpace \ Θ₁) = 0
      · rw [measureReal_def, h0]; simp
      · have hne : ψ0 ≠ ψ1 := by
          intro he
          have e1 : (ψ1 : Measure ℝ) Θ₁ = 1 := by
            rw [cp_coe E.G h1, Measure.smul_apply, Measure.restrict_apply hm, inter_self,
              smul_eq_mul, ENNReal.inv_mul_cancel h1 (measure_ne_top _ _)]
          have e0 : (ψ0 : Measure ℝ) Θ₁ = 0 := by
            rw [cp_coe E.G h0, Measure.smul_apply, Measure.restrict_apply hm]
            simp
          rw [he] at e0; rw [e0] at e1; exact zero_ne_one e1
        simp [onPath, hne]
    rw [this, add_zero]
    congr 1
    exact indicator_of_mem (mem_singleton_iff.mpr rfl) _
  refine ⟨{ψ1}, subset_rfl, ⟨hT, measurableSet_singleton _, ?_⟩, hval _ rfl⟩
  intro ψ hψ ψt _
  have hsupp : ψ = ψ1 ∨ (E.G (stateSpace \ Θ₁) ≠ 0 ∧ ψ = ψ0) := by
    by_cases h0 : E.G (stateSpace \ Θ₁) = 0
    · have e : detTest E.G Θ₁ = E.G Θ₁ • Measure.dirac ψ1 + (0:ℝ≥0∞) • Measure.dirac ψ1 := by
        unfold detTest; rw [h0, zero_smul, zero_smul]
      rw [e] at hψ
      have := two_supp (E.G Θ₁) 0 ψ1 ψ1 hψ
      rw [insert_eq_of_mem (mem_singleton _)] at this
      exact Or.inl this
    · have := two_supp (E.G Θ₁) (E.G (stateSpace \ Θ₁)) ψ1 ψ0 hψ
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h0, h⟩
  have hind : ({ψ1} : Set Posterior).indicator (acceptProb E) ψt = acceptProb E ψ1 ∨
      ({ψ1} : Set Posterior).indicator (acceptProb E) ψt = 0 := by
    by_cases ht : ψt = ψ1
    · left; rw [ht, indicator_of_mem (mem_singleton _)]
    · right; rw [indicator_of_notMem (show ψt ∉ ({ψ1} : Set Posterior) from ht)]
  rcases hsupp with h | ⟨h0, h⟩
  · rw [h]
    simp only [deviation, onPath, indicator_of_mem (mem_singleton ψ1)]
    rcases hind with e | e <;> rw [e]
    · exact max_le hmq le_rfl
    · simp [hmq]
  · have hne : ψ0 ≠ ψ1 := by
      intro he
      have e1 : (ψ1 : Measure ℝ) Θ₁ = 1 := by
        rw [cp_coe E.G h1, Measure.smul_apply, Measure.restrict_apply hm, inter_self,
          smul_eq_mul, ENNReal.inv_mul_cancel h1 (measure_ne_top _ _)]
      have e0 : (ψ0 : Measure ℝ) Θ₁ = 0 := by
        rw [cp_coe E.G h0, Measure.smul_apply, Measure.restrict_apply hm]
        simp
      rw [he] at e0; rw [e0] at e1; exact zero_ne_one e1
    have hne' : Θ₁ ≠ ∅ := by intro he; rw [he] at h1; simp at h1
    have hm0 : meanPayoff E.u ψ0 ≤ 0 := by
      unfold meanPayoff
      rw [cp_int E.G h0]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr measureReal_nonneg) (hic hne')
    rw [h]
    simp only [deviation, onPath, indicator_of_notMem (show ψ0 ∉ ({ψ1} : Set Posterior) from hne)]
    rcases hind with e | e <;> rw [e]
    · exact max_le le_rfl (mul_nonpos_of_nonpos_of_nonneg hm0 (q_nonneg E _))
    · simp

theorem t2_ii (Θ₁ : Set ℝ) (hsol : E.SolvesPStar Θ₁) :
    ∃ P ⊆ ({condPost E.G Θ₁} : Set Posterior),
      E.IsOptimalOutcome (detTest E.G Θ₁) P ∧ E.value (detTest E.G Θ₁) P = E.J Θ₁ := by
  obtain ⟨P, hPs, hf, hv⟩ := detTest_outcome E hE hsol
  refine ⟨P, hPs, ⟨hf, fun τ' P' h' => ?_⟩, hv⟩
  obtain ⟨R, hR, hle⟩ := t2_bound E hE τ' P' h'
  rw [hv]; exact hle.trans (hsol.2 R hR)

end T2
end UnanimousConsent

open scoped NNReal
namespace UCKom

lemma clamp_lip (a b : ℝ) : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  calc |max 0 (min 1 a) - max 0 (min 1 b)| = |max (min 1 a) 0 - max (min 1 b) 0| := by
        rw [max_comm 0, max_comm 0]
    _ ≤ |min 1 a - min 1 b| := abs_max_sub_max_le_abs _ _ _
    _ ≤ max |1 - 1| |a - b| := abs_min_sub_min_le_max _ _ _ _
    _ = |a - b| := by simp

/-- the convex set of measurable `[0,1]`-valued functions whose `φ`-integral lies in `I`. -/
lemma convex_K {G : Measure ℝ} [IsFiniteMeasure G] {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x, |φ x| ≤ C) {I : Set ℝ} (hI : Convex ℝ I) :
    Convex ℝ {h : ℝ → ℝ | Measurable h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧ ∫ x, φ x * h x ∂G ∈ I} := by
  intro h1 hh1 h2 hh2 a b ha hb hab
  have ib : ∀ h : ℝ → ℝ, Measurable h → (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
      Integrable (fun x => φ x * h x) G := fun h hm hb =>
    Integrable.of_bound (hφ.mul hm).aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      have : |h x| ≤ 1 := abs_le.mpr ⟨by linarith [(hb x).1], (hb x).2⟩
      nlinarith [abs_nonneg (φ x), abs_nonneg (h x), hC x])
  refine ⟨(hh1.1.const_smul a).add (hh2.1.const_smul b), fun x => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · nlinarith [(hh1.2.1 x).1, (hh2.2.1 x).1]
    · nlinarith [(hh1.2.1 x).2, (hh2.2.1 x).2]
  · have e : ∫ x, φ x * (a • h1 + b • h2) x ∂G =
        a * ∫ x, φ x * h1 x ∂G + b * ∫ x, φ x * h2 x ∂G := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add
        ((ib h1 hh1.1 hh1.2.1).const_mul a) ((ib h2 hh2.1 hh2.2.1).const_mul b)]
      congr 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; exact hI hh1.2.2 hh2.2.2 ha hb hab

/-- **Komlós limit of indicators.** -/
theorem komlos_limit (G : Measure ℝ) [IsProbabilityMeasure G] (T : ℕ → Set ℝ)
    (hT : ∀ k, MeasurableSet (T k)) :
    ∃ ω : ℝ → ℝ, Measurable ω ∧ (∀ x, 0 ≤ ω x ∧ ω x ≤ 1) ∧
      ∀ φ : ℝ → ℝ, Measurable φ → ∀ C, (∀ x, |φ x| ≤ C) → ∀ I : Set ℝ, Convex ℝ I → IsClosed I →
        ∀ N : ℕ, (∀ k, N ≤ k → ∫ x in T k, φ x ∂G ∈ I) → ∫ x, ω x * φ x ∂G ∈ I := by
  set f : ℕ → ℝ → ℝ := fun k => (T k).indicator 1 with hf_def
  have hfm : ∀ k, Measurable (f k) := fun k => measurable_const.indicator (hT k)
  have hf01 : ∀ k x, 0 ≤ f k x ∧ f k x ≤ 1 := fun k x => by
    by_cases hx : x ∈ T k <;> simp [f, hx]
  have hUI : UniformIntegrable f 1 G := by
    refine uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun k => (hfm k).aestronglyMeasurable)
      fun ε hε => ⟨2, fun k => ?_⟩
    have : {x | (2 : ℝ≥0) ≤ ‖f k x‖₊}.indicator (f k) = 0 := by
      funext x
      simp only [indicator, mem_setOf_eq, Pi.zero_apply]
      split_ifs with h
      · exfalso
        have h1 : ‖f k x‖₊ ≤ 1 := by
          rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [(hf01 k x).1], (hf01 k x).2⟩
        have : (2 : ℝ≥0) ≤ 1 := h.trans h1
        norm_num at this
      · rfl
    rw [this]; simp
  obtain ⟨g, glim, hglim, hg, hconv⟩ := komlos_L1 hUI
  -- every `g n` is a measurable `[0,1]`-valued function
  have hgK : ∀ n, Measurable (g n) ∧ ∀ x, 0 ≤ g n x ∧ g n x ≤ 1 := by
    intro n
    have hsub : range (fun m => f (n + m)) ⊆
        {h : ℝ → ℝ | Measurable h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧ ∫ x, (0:ℝ) * h x ∂G ∈ univ} := by
      rintro _ ⟨m, rfl⟩; exact ⟨hfm _, hf01 _, mem_univ _⟩
    have := convexHull_min hsub (convex_K (G := G) measurable_const (C := 0) (by simp)
      convex_univ) (hg n)
    exact ⟨this.1, this.2.1⟩
  -- the clamped measurable version of the limit
  set ω0 := hglim.1.mk glim
  have hω0 : glim =ᵐ[G] ω0 := hglim.1.ae_eq_mk
  set ω : ℝ → ℝ := fun x => max 0 (min 1 (ω0 x))
  have hωm : Measurable ω :=
    measurable_const.max (measurable_const.min hglim.1.stronglyMeasurable_mk.measurable)
  have hω01 : ∀ x, 0 ≤ ω x ∧ ω x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hconv' : Tendsto (fun n => eLpNorm (g n - ω) 1 G) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun n => zero_le) (fun n => ?_)
    apply eLpNorm_mono_ae
    filter_upwards [hω0] with x hx
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [hx]
    have e : g n x = max 0 (min 1 (g n x)) := by
      rw [min_eq_right ((hgK n).2 x).2, max_eq_right ((hgK n).2 x).1]
    calc |g n x - ω x| = |max 0 (min 1 (g n x)) - max 0 (min 1 (ω0 x))| := by rw [← e]
      _ ≤ |g n x - ω0 x| := clamp_lip _ _
  refine ⟨ω, hωm, hω01, fun φ hφ C hC I hI hIc N hN => ?_⟩
  have ib : ∀ h : ℝ → ℝ, Measurable h → (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
      Integrable (fun x => h x * φ x) G := fun h hm hb =>
    Integrable.of_bound (hm.mul hφ).aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      have : |h x| ≤ 1 := abs_le.mpr ⟨by linarith [(hb x).1], (hb x).2⟩
      nlinarith [abs_nonneg (φ x), abs_nonneg (h x), hC x])
  have hlim : Tendsto (fun n => ∫ x, g n x * φ x ∂G) atTop (𝓝 (∫ x, ω x * φ x ∂G)) := by
    apply tendsto_integral_of_L1 _ (ib ω hωm hω01).aestronglyMeasurable
      (Eventually.of_forall fun n => ib _ (hgK n).1 (hgK n).2)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n => ENNReal.ofReal C * eLpNorm (g n - ω) 1 G) ?_ (fun n => zero_le) (fun n => ?_)
    · simpa using ENNReal.Tendsto.const_mul hconv' (Or.inr ENNReal.ofReal_ne_top)
    · show ∫⁻ x, ‖g n x * φ x - ω x * φ x‖ₑ ∂G ≤ ENNReal.ofReal C * eLpNorm (g n - ω) 1 G
      rw [eLpNorm_one_eq_lintegral_enorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro x
      simp only [Pi.sub_apply]
      rw [← sub_mul, enorm_mul, mul_comm]
      gcongr
      rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hC x)
  apply hIc.mem_of_tendsto hlim
  filter_upwards [eventually_ge_atTop N] with n hn
  have hsub : range (fun m => f (n + m)) ⊆
      {h : ℝ → ℝ | Measurable h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧ ∫ x, φ x * h x ∂G ∈ I} := by
    rintro _ ⟨m, rfl⟩
    refine ⟨hfm _, hf01 _, ?_⟩
    have e : ∫ x, φ x * f (n + m) x ∂G = ∫ x in T (n + m), φ x ∂G := by
      rw [← integral_indicator (hT _)]
      congr 1; funext x
      by_cases hx : x ∈ T (n + m) <;> simp [f, hx]
    rw [e]; exact hN _ (by omega)
  have := (convexHull_min hsub (convex_K hφ hC hI) (hg n)).2.2
  simpa [mul_comm] using this

end UCKom

namespace UnanimousConsent
namespace T2
open PostLib T1

lemma chain_lim (F : Measure ℝ) [IsFiniteMeasure F] (A : ℕ → Set ℝ)
    (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A ∨ Antitone A) :
    ∃ f, Tendsto (fun n => F.real (A n)) atTop (𝓝 f) ∧
      f ≤ F.real {x | ∃ N, ∀ k, N ≤ k → x ∈ A k} := by
  rcases hmono with hm | hm
  · refine ⟨F.real (⋃ n, A n), ?_, ?_⟩
    · have h := tendsto_measure_iUnion_atTop (μ := F) hm
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
    · apply measureReal_mono _ (measure_ne_top _ _)
      intro x hx
      obtain ⟨N, hN⟩ := mem_iUnion.mp hx
      exact ⟨N, fun k hk => hm hk hN⟩
  · refine ⟨F.real (⋂ n, A n), ?_, ?_⟩
    · have h := tendsto_measure_iInter_atTop (μ := F) (fun n => (hA n).nullMeasurableSet) hm
        ⟨0, measure_ne_top _ _⟩
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
    · apply measureReal_mono _ (measure_ne_top _ _)
      intro x hx
      exact ⟨0, fun k _ => mem_iInter.mp hx k⟩

variable (E : Env) (hE : E.Standing)
include hE

lemma ex_J_bound : ∃ C : ℝ, ∀ Θ₁, Θ₁ ⊆ stateSpace → E.J Θ₁ ≤ C := by
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨C, hC⟩ := hE.u_bdd
  refine ⟨C, fun Θ₁ hΘ₁ => ?_⟩
  have hn : ‖∫ θ in Θ₁, E.u θ ∂E.G‖ ≤ C * E.G.real Θ₁ :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      (fun θ hθ => by simpa [Real.norm_eq_abs] using hC θ (hΘ₁ hθ))
  have hC0 : 0 ≤ C := by
    obtain ⟨θ, hθ, _⟩ := hE.u_neg
    exact (abs_nonneg _).trans (hC θ hθ)
  have hG1 : E.G.real Θ₁ ≤ 1 := measureReal_le_one
  have hF0 : 0 ≤ E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} := measureReal_nonneg
  have hF1 : E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} ≤ 1 := measureReal_le_one
  unfold Env.J
  have h1 : (∫ θ in Θ₁, E.u θ ∂E.G) ≤ C := by
    have := (Real.norm_eq_abs _ ▸ hn)
    have := le_abs_self (∫ θ in Θ₁, E.u θ ∂E.G)
    nlinarith
  rcases le_total 0 (∫ θ in Θ₁, E.u θ ∂E.G) with h | h
  · nlinarith
  · nlinarith

lemma ex_bdd : BddAbove (E.J '' {Θ₁ | E.PStarFeasible Θ₁}) := by
  obtain ⟨C, hC⟩ := ex_J_bound E hE
  refine ⟨C, ?_⟩
  rintro _ ⟨Θ₁, hΘ₁, rfl⟩
  exact hC Θ₁ hΘ₁.2.1

lemma ex_acc_meas (Θ₁ : Set ℝ) :
    MeasurableSet {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} := by
  have := hE.G_prob
  have hm : Measurable (fun l => ∫ θ in Θ₁, E.v θ l ∂E.G) :=
    (StronglyMeasurable.integral_prod_left (μ := E.G.restrict Θ₁)
      hE.v_meas.stronglyMeasurable).measurable
  exact hE.Λ_meas.inter (measurableSet_le measurable_const hm)

lemma ex_gain_mono (Θ₁ : Set ℝ) (hΘ : MeasurableSet Θ₁)
    (hsub : Θ₁ ⊆ stateSpace) {x y : ℝ} (hx : x ∈ E.Λ) (hy : y ∈ E.Λ) (hxy : x ≤ y) :
    ∫ θ in Θ₁, E.v θ x ∂E.G ≤ ∫ θ in Θ₁, E.v θ y ∂E.G := by
  have := hE.G_prob
  obtain ⟨C, hC⟩ := hE.v_bdd
  have hint : ∀ z ∈ E.Λ, IntegrableOn (fun θ => E.v θ z) Θ₁ E.G := by
    intro z hz
    refine IntegrableOn.of_bound (measure_lt_top _ _) ?_ C ?_
    · exact (hE.v_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · rw [ae_restrict_iff' hΘ]
      exact Filter.Eventually.of_forall fun θ hθ => by
        simpa [Real.norm_eq_abs] using hC θ (hsub hθ) z hz
  exact setIntegral_mono_on (hint x hx) (hint y hy) hΘ fun θ hθ =>
    (hE.v_strictMono θ (hsub hθ)).monotoneOn hx hy hxy

/-- acceptance sets of two proposal sets are nested. -/
lemma acc_total {R R' : Set ℝ} (hR : MeasurableSet R) (hRs : R ⊆ stateSpace)
    (hR' : MeasurableSet R') (hRs' : R' ⊆ stateSpace) :
    {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in R, E.v θ l ∂E.G} ⊆ {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in R', E.v θ l ∂E.G} ∨
    {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in R', E.v θ l ∂E.G} ⊆ {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in R, E.v θ l ∂E.G} := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨x, ⟨hxΛ, hx⟩, hx'⟩ := not_subset.mp h1
  obtain ⟨y, ⟨hyΛ, hy⟩, hy'⟩ := not_subset.mp h2
  simp only [mem_setOf_eq, not_and, not_le] at hx' hy'
  rcases le_total x y with hxy | hxy
  · have := ex_gain_mono E hE R hR hRs hxΛ hyΛ hxy
    exact absurd (hy' hyΛ) (not_lt.mpr (hx.trans this))
  · have := ex_gain_mono E hE R' hR' hRs' hyΛ hxΛ hxy
    exact absurd (hx' hxΛ) (not_lt.mpr (hy.trans this))

theorem t2_i : ∃ Θ₁, E.SolvesPStar Θ₁ := by
  have := hE.G_prob
  have := hE.F_prob
  set V := E.optValue with hV
  have hbdd := ex_bdd E hE
  have hle : ∀ R, E.PStarFeasible R → E.J R ≤ V := fun R hR => le_csSup hbdd ⟨R, hR, rfl⟩
  have hempty : E.PStarFeasible ∅ := ⟨MeasurableSet.empty, empty_subset _, fun h => absurd rfl h⟩
  by_cases hV0 : V ≤ 0
  · refine ⟨∅, hempty, fun R hR => ?_⟩
    have : E.J ∅ = 0 := by unfold Env.J; simp
    rw [this]; exact (hle R hR).trans hV0
  push Not at hV0
  -- a maximizing sequence
  have hex : ∀ n : ℕ, ∃ R, E.PStarFeasible R ∧ V - V / 2 * (1 / ((n:ℝ) + 1)) < E.J R := by
    intro n
    have hlt : V - V / 2 * (1 / ((n:ℝ) + 1)) < V := by
      have : 0 < V / 2 * (1 / ((n:ℝ) + 1)) := by positivity
      linarith
    obtain ⟨_, ⟨R, hR, rfl⟩, hJ⟩ := exists_lt_of_lt_csSup
      (Set.Nonempty.image _ ⟨∅, hempty⟩) hlt
    exact ⟨R, hR, hJ⟩
  choose R hRf hRJ using hex
  have hRm : ∀ n, MeasurableSet (R n) := fun n => (hRf n).1
  have hRs : ∀ n, R n ⊆ stateSpace := fun n => (hRf n).2.1
  set a : ℕ → ℝ := fun n => ∫ θ in R n, E.u θ ∂E.G with ha_def
  set A : ℕ → Set ℝ := fun n => {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in R n, E.v θ l ∂E.G} with hA_def
  have hJaf : ∀ n, E.J (R n) = a n * E.F.real (A n) := fun n => rfl
  have hJpos : ∀ n, 0 < E.J (R n) := by
    intro n
    have h1 : 1 / ((n:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have : V / 2 * (1 / ((n:ℝ) + 1)) ≤ V / 2 := by
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ V / 2)
      linarith
    linarith [hRJ n]
  have hapos : ∀ n, 0 < a n := by
    intro n
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h (measureReal_nonneg (μ := E.F) (s := A n))
    linarith [hJpos n, hJaf n]
  obtain ⟨Cu, hCu0, hCu⟩ := Cu_spec E hE
  have huΘ : IntegrableOn E.u stateSpace E.G :=
    intOn_bdd E hE hE.u_meas hCu (show MeasurableSet stateSpace from measurableSet_Icc) subset_rfl
  have haΘ : ∀ n, ∫ x in stateSpace, E.u x ∂E.G ≤ a n := by
    intro n
    have hne : R n ≠ ∅ := by
      intro h
      have : a n = 0 := by simp [ha_def, h]
      linarith [hapos n]
    have hic := (hRf n).2.2 hne
    rw [setIntegral_sdiff (hRm n) huΘ (hRs n)] at hic
    simp only [ha_def]; linarith
  have habdd : ∀ n, |a n| ≤ Cu := by
    intro n
    have hn : ‖∫ θ in R n, E.u θ ∂E.G‖ ≤ Cu * E.G.real (R n) :=
      norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
        (fun θ hθ => by simpa [Real.norm_eq_abs] using hCu θ (hRs n hθ))
    have hG1 : E.G.real (R n) ≤ 1 := measureReal_le_one
    rw [Real.norm_eq_abs] at hn
    calc |a n| ≤ Cu * E.G.real (R n) := hn
      _ ≤ Cu * 1 := mul_le_mul_of_nonneg_left hG1 hCu0
      _ = Cu := mul_one _
  have hJlim : Tendsto (fun n => E.J (R n)) atTop (𝓝 V) := by
    have hc : Tendsto (fun n : ℕ => V - V / 2 * (1 / ((n:ℝ) + 1))) atTop (𝓝 V) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (V / 2)).const_sub V
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hc tendsto_const_nhds
      (fun n => (hRJ n).le) (fun n => hle _ (hRf n))
  -- monotone subsequence of the acceptance sets
  obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq (fun X Y : Set ℝ => X ⊆ Y) A
  have hmono1 : Monotone (fun n => A (g n)) ∨ Antitone (fun n => A (g n)) := by
    rcases hg with hg | hg
    · left; intro m n hmn
      rcases hmn.lt_or_eq with h | h
      · exact hg m n h
      · rw [h]
    · right; intro m n hmn
      rcases hmn.lt_or_eq with h | h
      · rcases acc_total E hE (hRm (g m)) (hRs (g m)) (hRm (g n)) (hRs (g n)) with h' | h'
        · exact absurd h' (hg m n h)
        · exact h'
      · rw [h]
  -- convergent subsequence of the proposal payoffs
  obtain ⟨astar, -, φ, hφ, haφ⟩ := tendsto_subseq_of_bounded (x := fun n => a (g n))
    (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨Cu, by
      rintro _ ⟨n, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact habdd (g n)⟩) (fun n => mem_range_self n)
  set ψ : ℕ → ℕ := fun k => g (φ k) with hψ_def
  have hψ : StrictMono ψ := g.strictMono.comp hφ
  have hmono : Monotone (fun k => A (ψ k)) ∨ Antitone (fun k => A (ψ k)) := by
    rcases hmono1 with h | h
    · exact Or.inl (h.comp hφ.monotone)
    · exact Or.inr (h.comp_monotone hφ.monotone)
  obtain ⟨fstar, hflim, hfS⟩ := chain_lim E.F (fun k => A (ψ k))
    (fun k => ex_acc_meas E hE (R (ψ k))) hmono
  have haψ : Tendsto (fun k => a (ψ k)) atTop (𝓝 astar) := haφ
  have hVeq : V = astar * fstar := by
    have h1 : Tendsto (fun k => E.J (R (ψ k))) atTop (𝓝 V) := hJlim.comp hψ.tendsto_atTop
    have h2 : Tendsto (fun k => E.J (R (ψ k))) atTop (𝓝 (astar * fstar)) := by
      simp only [hJaf]; exact haψ.mul hflim
    exact tendsto_nhds_unique h1 h2
  have hastar0 : 0 ≤ astar := ge_of_tendsto' haψ fun k => (hapos _).le
  have hastarΘ : ∫ x in stateSpace, E.u x ∂E.G ≤ astar := ge_of_tendsto' haψ fun k => haΘ _
  have hfstar0 : 0 ≤ fstar := ge_of_tendsto' hflim fun k => measureReal_nonneg
  set S := {x | ∃ N, ∀ k, N ≤ k → x ∈ A (ψ k)} with hS_def
  have hSΛ : S ⊆ E.Λ := fun x ⟨N, hN⟩ => (hN N le_rfl).1
  have hSne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : fstar ≤ 0 := by rw [h] at hfS; simpa using hfS
    have : fstar = 0 := le_antisymm this hfstar0
    rw [this, mul_zero] at hVeq; linarith
  -- Komlós limit
  obtain ⟨ω, hωm, hω01, hωK⟩ := UCKom.komlos_limit E.G (fun k => R (ψ k)) (fun k => hRm _)
  set ν : Measure ℝ := E.G.withDensity (fun x => ((Real.toNNReal (ω x) : ℝ≥0) : ℝ≥0∞)) with hν_def
  have hνle : ν ≤ E.G := by
    rw [Measure.le_iff]
    intro s hs
    rw [hν_def, withDensity_apply _ hs]
    calc ∫⁻ x in s, ((Real.toNNReal (ω x) : ℝ≥0) : ℝ≥0∞) ∂E.G ≤ ∫⁻ x in s, 1 ∂E.G := by
          apply lintegral_mono; intro x
          simp only [ENNReal.coe_le_one_iff]
          rw [Real.toNNReal_le_one]; exact (hω01 x).2
      _ = E.G s := by rw [setLIntegral_one]
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le E.G hνle
  have hνint : ∀ h : ℝ → ℝ, ∫ x, h x ∂ν = ∫ x, ω x * h x ∂E.G := by
    intro h
    rw [hν_def, integral_withDensity_eq_integral_smul (f := fun x => (ω x).toNNReal)
      hωm.real_toNNReal]
    congr 1; funext x
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hω01 x).1]
  set ut := stateSpace.indicator E.u with hut
  have hutm : Measurable ut := hE.u_meas.indicator measurableSet_Icc
  have hutb : ∀ x, |ut x| ≤ Cu := ind_bdd hCu0 hCu
  have hTu : ∀ k, ∫ x in R (ψ k), ut x ∂E.G = a (ψ k) := by
    intro k
    apply setIntegral_congr_fun (hRm _)
    intro x hx; exact indicator_of_mem (hRs _ hx) E.u
  have hX : astar ≤ ∫ x, ut x ∂ν := by
    rw [hνint]
    apply le_of_forall_lt
    intro c hc
    have hc' : (c + astar) / 2 < astar := by linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 haψ).1 _ hc')
    have := hωK ut hutm Cu hutb (Ici ((c + astar) / 2)) (convex_Ici _) isClosed_Ici N
      (fun k hk => by rw [hTu]; exact (hN k hk).le)
    rw [mem_Ici] at this
    linarith
  have hSν : ∀ l ∈ S, 0 ≤ ∫ x, stateSpace.indicator (fun θ => E.v θ l) x ∂ν := by
    rintro l ⟨N, hN⟩
    obtain ⟨Cv, hCv0, hCvb⟩ := vt_bdd E hE
    rw [hνint]
    have hlΛ := (hN N le_rfl).1
    have := hωK (stateSpace.indicator (fun θ => E.v θ l))
      ((vl_meas E hE l).indicator measurableSet_Icc) Cv (hCvb l hlΛ) (Ici 0) (convex_Ici 0)
      isClosed_Ici N (fun k hk => by
        rw [mem_Ici, setIntegral_congr_fun (hRm _)
          (fun x hx => indicator_of_mem (hRs _ hx) (fun θ => E.v θ l))]
        exact (hN k hk).2)
    exact this
  obtain ⟨Rst, hRf', hRJ'⟩ := measure_to_set E hE hνle S hSΛ hSne hSν (hastar0.trans hX)
    (hastarΘ.trans hX)
  refine ⟨Rst, hRf', fun R' hR' => ?_⟩
  calc E.J R' ≤ V := hle R' hR'
    _ = astar * fstar := hVeq
    _ ≤ (∫ x, stateSpace.indicator E.u x ∂ν) * E.F.real S :=
        mul_le_mul hX hfS hfstar0 (hastar0.trans hX)
    _ ≤ E.J Rst := hRJ'

end T2
end UnanimousConsent

namespace UnanimousConsent

lemma unif_apply (t : Set ℝ) : uniformPrior t = 2⁻¹ * volume (stateSpace ∩ t) := by
  unfold uniformPrior
  rw [ProbabilityTheory.cond_apply (show MeasurableSet stateSpace from measurableSet_Icc)]
  simp [stateSpace, Real.volume_Icc]
  norm_num

instance unif_prob : IsProbabilityMeasure uniformPrior := by
  unfold uniformPrior
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite <;> simp [stateSpace, Real.volume_Icc]

lemma unif_real (t : Set ℝ) : uniformPrior.real t = volume.real (stateSpace ∩ t) / 2 := by
  rw [measureReal_def, unif_apply, ENNReal.toReal_mul, measureReal_def]
  simp; ring

lemma unif_real_Icc {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    uniformPrior.real (Icc a b) = (b - a) / 2 := by
  rw [unif_real, stateSpace, Icc_inter_Icc, max_eq_right ha, min_eq_right hb,
    Real.volume_real_Icc_of_le hab]

lemma unif_compl : uniformPrior stateSpaceᶜ = 0 := by
  rw [unif_apply]; simp

lemma unif_ac : uniformPrior ≪ volume := by
  unfold uniformPrior
  exact (Measure.smul_absolutelyContinuous).trans Measure.restrict_le_self.absolutelyContinuous

namespace S51
open PostLib

lemma unif_setInt {S : Set ℝ} (hS : MeasurableSet S) (f : ℝ → ℝ) :
    ∫ x in S, f x ∂uniformPrior = 2⁻¹ * ∫ x in S ∩ stateSpace, f x := by
  unfold uniformPrior
  rw [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
    Measure.restrict_restrict hS]
  simp [stateSpace, Real.volume_Icc]
  norm_num

lemma unif_int_Icc {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    ∫ x in Icc a b, x ∂uniformPrior = (b ^ 2 - a ^ 2) / 4 := by
  rw [unif_setInt measurableSet_Icc, stateSpace, Icc_inter_Icc, max_eq_left ha, min_eq_left hb,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, integral_id]
  ring

end S51
end UnanimousConsent

namespace UnanimousConsent
namespace S51
open PostLib

lemma unif_Θ : uniformPrior.real stateSpace = 1 := by
  rw [stateSpace, unif_real_Icc le_rfl le_rfl (by norm_num)]; norm_num

lemma unif_int_Θ : ∫ x in stateSpace, x ∂uniformPrior = 0 := by
  rw [stateSpace, unif_int_Icc le_rfl le_rfl (by norm_num)]; norm_num

lemma cp_self {A : Set ℝ} (hA : MeasurableSet A) (h : uniformPrior A ≠ 0) :
    (condPost uniformPrior A : Measure ℝ) A = 1 := by
  rw [T2.cp_coe uniformPrior h, Measure.smul_apply, Measure.restrict_apply hA, inter_self,
    smul_eq_mul, ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

lemma cp_disj {A B : Set ℝ} (hA : MeasurableSet A) (h : uniformPrior B ≠ 0) (hd : Disjoint A B) :
    (condPost uniformPrior B : Measure ℝ) A = 0 := by
  rw [T2.cp_coe uniformPrior h, Measure.smul_apply, Measure.restrict_apply hA,
    hd.inter_eq, measure_empty, smul_zero]

section iv
variable {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1)
include ha hab hb

lemma iv_real : uniformPrior.real (Icc a b) = (b - a) / 2 := unif_real_Icc ha hb hab.le

lemma iv_ne : uniformPrior (Icc a b) ≠ 0 := by
  intro h
  have := iv_real ha hab hb
  rw [measureReal_def, h] at this; simp at this; linarith

lemma iv_sub : Icc a b ⊆ stateSpace := fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩

lemma iv_compl_real : uniformPrior.real (stateSpace \ Icc a b) = 1 - (b - a) / 2 := by
  rw [measureReal_diff (iv_sub ha hab hb) measurableSet_Icc, unif_Θ, iv_real ha hab hb]

lemma iv_compl_ne (hne : -1 < a ∨ b < 1) : uniformPrior (stateSpace \ Icc a b) ≠ 0 := by
  intro h
  have := iv_compl_real ha hab hb
  rw [measureReal_def, h] at this; simp at this
  rcases hne with h' | h' <;> linarith

lemma iv_compl_int : ∫ x in stateSpace \ Icc a b, x ∂uniformPrior = -((b ^ 2 - a ^ 2) / 4) := by
  have hi : IntegrableOn (fun x : ℝ => x) stateSpace uniformPrior :=
    continuous_id.integrableOn_Icc (a := -1) (b := 1)
  rw [setIntegral_sdiff measurableSet_Icc hi (iv_sub ha hab hb), unif_int_Θ,
    unif_int_Icc ha hb hab.le]
  ring

lemma iv_mean : meanPayoff (fun θ => θ) (condPost uniformPrior (Icc a b)) = (a + b) / 2 := by
  unfold meanPayoff
  rw [T2.cp_int uniformPrior (iv_ne ha hab hb), iv_real ha hab hb, unif_int_Icc ha hb hab.le]
  have : b - a ≠ 0 := by linarith
  field_simp; ring

lemma iv_gain (l : ℝ) :
    agentGain (fun θ l => l - θ) l (condPost uniformPrior (Icc a b)) = l - (a + b) / 2 := by
  unfold agentGain
  have hi : IntegrableOn (fun x : ℝ => x) (Icc a b) uniformPrior := continuous_id.integrableOn_Icc
  rw [T2.cp_int uniformPrior (iv_ne ha hab hb)]
  simp only []
  rw [integral_sub (integrable_const l) hi, setIntegral_const, smul_eq_mul, iv_real ha hab hb,
    unif_int_Icc ha hb hab.le]
  have : b - a ≠ 0 := by linarith
  field_simp; ring

lemma iv_mean0 (hne : -1 < a ∨ b < 1) (hsum : 0 ≤ a + b) :
    meanPayoff (fun θ => θ) (condPost uniformPrior (stateSpace \ Icc a b)) ≤ 0 := by
  unfold meanPayoff
  rw [T2.cp_int uniformPrior (iv_compl_ne ha hab hb hne), iv_compl_int ha hab hb]
  apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr measureReal_nonneg)
  nlinarith

lemma iv_psi_ne (hne : -1 < a ∨ b < 1) :
    condPost uniformPrior (stateSpace \ Icc a b) ≠ condPost uniformPrior (Icc a b) := by
  intro h
  have h1 := cp_self measurableSet_Icc (iv_ne ha hab hb)
  rw [← h, cp_disj measurableSet_Icc (iv_compl_ne ha hab hb hne) disjoint_sdiff_right] at h1
  exact zero_ne_one h1

lemma iv_det_int (hne : -1 < a ∨ b < 1) (f : Posterior → ℝ) :
    ∫ ψ, ({condPost uniformPrior (Icc a b)} : Set Posterior).indicator f ψ
      ∂(detTest uniformPrior (Icc a b)) = uniformPrior.real (Icc a b) * f (condPost uniformPrior (Icc a b)) := by
  unfold detTest
  rw [two_int (measure_ne_top _ _) (measure_ne_top _ _), indicator_of_mem (mem_singleton _),
    indicator_of_notMem (show condPost uniformPrior (stateSpace \ Icc a b) ∉
      ({condPost uniformPrior (Icc a b)} : Set Posterior) from iv_psi_ne ha hab hb hne)]
  simp [measureReal_def]

lemma iv_trust (hne : -1 < a ∨ b < 1) (hsum : 0 ≤ a + b) (q : Posterior → ℝ)
    (hq : ∀ ψ, 0 ≤ q ψ) :
    IsTrustworthyWith (meanPayoff (fun θ => θ)) q (detTest uniformPrior (Icc a b))
      {condPost uniformPrior (Icc a b)} := by
  intro ψ hψ ψt _
  have hψ' := two_supp _ _ _ _ hψ
  have hm1 : 0 ≤ meanPayoff (fun θ => θ) (condPost uniformPrior (Icc a b)) := by
    rw [iv_mean ha hab hb]; linarith
  have hind : ({condPost uniformPrior (Icc a b)} : Set Posterior).indicator q ψt ≤
      q (condPost uniformPrior (Icc a b)) ∨ True := Or.inr trivial
  have hind0 : 0 ≤ ({condPost uniformPrior (Icc a b)} : Set Posterior).indicator q ψt :=
    indicator_nonneg (fun _ _ => hq _) _
  by_cases h1 : ψ = condPost uniformPrior (Icc a b)
  · rw [h1]
    simp only [deviation, onPath, indicator_of_mem (mem_singleton _)]
    apply max_le (mul_nonneg hm1 (hq _))
    apply mul_le_mul_of_nonneg_left _ hm1
    by_cases ht : ψt = condPost uniformPrior (Icc a b)
    · rw [ht, indicator_of_mem (mem_singleton _)]
    · rw [indicator_of_notMem (show ψt ∉ ({condPost uniformPrior (Icc a b)} : Set Posterior)
        from ht)]; exact hq _
  · have h0 : ψ = condPost uniformPrior (stateSpace \ Icc a b) := by
      rcases hψ' with h | h
      · exact absurd h h1
      · exact h
    simp only [deviation, onPath, indicator_of_notMem (show ψ ∉
      ({condPost uniformPrior (Icc a b)} : Set Posterior) from h1)]
    rw [h0]
    exact max_le le_rfl (mul_nonpos_of_nonpos_of_nonneg (iv_mean0 ha hab hb hne hsum) hind0)

end iv
end S51
end UnanimousConsent

namespace UnanimousConsent
namespace S51
open PostLib

lemma two_int_R {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (x y : ℝ) (f : ℝ → ℝ) :
    ∫ l, f l ∂(a • Measure.dirac x + b • Measure.dirac y) = a.toReal * f x + b.toReal * f y := by
  have i1 : Integrable f (a • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ha
  have i2 : Integrable f (b • Measure.dirac y) :=
    (integrable_dirac (by simp)).smul_measure hb
  rw [integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, smul_eq_mul, smul_eq_mul]

lemma sec51_standing (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) : (sec51Env ε).Standing where
  G_prob := unif_prob
  G_supp := unif_compl
  G_density := unif_ac
  Λ_meas := (measurableSet_singleton _).insert _
  F_prob := by
    refine ⟨?_⟩
    simp only [sec51Env, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) h0.le]; simp
  F_supp := by
    simp [sec51Env, Measure.add_apply]
  u_meas := measurable_id
  u_bdd := ⟨1, fun θ hθ => abs_le.mpr hθ⟩
  u_neg := ⟨-1, ⟨le_rfl, by norm_num⟩, by norm_num [sec51Env]⟩
  u_pos := ⟨1, ⟨by norm_num, le_rfl⟩, by norm_num [sec51Env]⟩
  v_meas := measurable_snd.sub measurable_fst
  v_bdd := ⟨2, fun θ hθ l hl => by
    simp only [sec51Env, mem_insert_iff, mem_singleton_iff] at hl ⊢
    have := hθ.1; have := hθ.2
    rw [abs_le]; rcases hl with rfl | rfl <;> constructor <;> linarith⟩
  v_strictMono := fun θ _ a _ b _ hab => by simp only [sec51Env]; linarith
  v_neg := fun l hl => ⟨1, ⟨by norm_num, le_rfl⟩, by
    simp only [sec51Env, mem_insert_iff, mem_singleton_iff] at hl ⊢
    rcases hl with rfl | rfl <;> norm_num⟩
  v_pos := fun l hl => ⟨-1, ⟨le_rfl, by norm_num⟩, by
    simp only [sec51Env, mem_insert_iff, mem_singleton_iff] at hl ⊢
    rcases hl with rfl | rfl <;> norm_num⟩

lemma sec51_sec5 (ε : ℝ) : (sec51Env ε).IsSec5 :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun l hl => by
    simp only [sec51Env, mem_insert_iff, mem_singleton_iff] at hl
    rcases hl with rfl | rfl <;> norm_num⟩

/-- a two-interval menu: the type `1/3` gets `[a₂, b₂]`, every other report `[a₁, b₁]`. -/
noncomputable def mech (a1 b1 a2 b2 : ℝ) : Mechanism where
  τ := fun l => if l = 1 / 3 then detTest uniformPrior (Icc a2 b2) else detTest uniformPrior (Icc a1 b1)
  P := fun l => if l = 1 / 3 then {condPost uniformPrior (Icc a2 b2)}
    else {condPost uniformPrior (Icc a1 b1)}

lemma menu_eq : sec51Menu = mech 0 1 (1 / 12) (7 / 12) := rfl

/-- admissible intervals: inside `Θ`, nondegenerate, not all of `Θ`, nonnegative mean. -/
def Good (a b : ℝ) : Prop := -1 ≤ a ∧ a < b ∧ b ≤ 1 ∧ (-1 < a ∨ b < 1) ∧ 0 ≤ a + b

lemma pp_iv (ε : ℝ) {a b : ℝ} (h : Good a b) (l : ℝ) :
    valueWith (meanPayoff (sec51Env ε).u) (knownTypeAccept (sec51Env ε) l)
      (detTest uniformPrior (Icc a b)) {condPost uniformPrior (Icc a b)} =
      (b - a) / 2 * ((a + b) / 2 * (if 0 ≤ l - (a + b) / 2 then 1 else 0)) := by
  obtain ⟨ha, hab, hb, hne, _⟩ := h
  unfold valueWith onPath
  rw [iv_det_int ha hab hb hne, iv_real ha hab hb]
  simp only [knownTypeAccept]
  rw [show (sec51Env ε).u = fun θ => θ from rfl, show (sec51Env ε).v = fun θ l => l - θ from rfl,
    iv_mean ha hab hb, iv_gain ha hab hb]

lemma ap_iv (ε : ℝ) {a b : ℝ} (h : Good a b) (l : ℝ) :
    ∫ ψ, ({condPost uniformPrior (Icc a b)} : Set Posterior).indicator
      (fun ψ => max (agentGain (sec51Env ε).v l ψ) 0) ψ ∂(detTest uniformPrior (Icc a b)) =
      (b - a) / 2 * max (l - (a + b) / 2) 0 := by
  obtain ⟨ha, hab, hb, hne, _⟩ := h
  rw [iv_det_int ha hab hb hne, iv_real ha hab hb]
  rw [show (sec51Env ε).v = fun θ l => l - θ from rfl, iv_gain ha hab hb]

lemma mech_pp (ε : ℝ) {a1 b1 a2 b2 : ℝ} (h1 : Good a1 b1) (h2 : Good a2 b2) (l : ℝ) :
    (mech a1 b1 a2 b2).principalPayoff (sec51Env ε) l =
      if l = 1 / 3 then (b2 - a2) / 2 * ((a2 + b2) / 2 * (if 0 ≤ l - (a2 + b2) / 2 then 1 else 0))
      else (b1 - a1) / 2 * ((a1 + b1) / 2 * (if 0 ≤ l - (a1 + b1) / 2 then 1 else 0)) := by
  unfold Mechanism.principalPayoff
  by_cases hl : l = 1 / 3
  · simp only [mech, hl, if_true]; exact pp_iv ε h2 _
  · simp only [mech, hl, if_false]; exact pp_iv ε h1 _

lemma mech_ap (ε : ℝ) {a1 b1 a2 b2 : ℝ} (h1 : Good a1 b1) (h2 : Good a2 b2) (l l' : ℝ) :
    (mech a1 b1 a2 b2).agentPayoff (sec51Env ε) l l' =
      if l' = 1 / 3 then (b2 - a2) / 2 * max (l - (a2 + b2) / 2) 0
      else (b1 - a1) / 2 * max (l - (a1 + b1) / 2) 0 := by
  unfold Mechanism.agentPayoff
  by_cases hl : l' = 1 / 3
  · simp only [mech, hl, if_true]; exact ap_iv ε h2 _
  · simp only [mech, hl, if_false]; exact ap_iv ε h1 _

theorem mech_adm (ε : ℝ) (h0 : 0 < ε) (h1' : ε < 1) {a1 b1 a2 b2 : ℝ} (h1 : Good a1 b1)
    (h2 : Good a2 b2)
    (hic1 : (b2 - a2) / 2 * max (2 / 3 - (a2 + b2) / 2) 0 ≤ (b1 - a1) / 2 * max (2 / 3 - (a1 + b1) / 2) 0)
    (hic2 : (b1 - a1) / 2 * max (1 / 3 - (a1 + b1) / 2) 0 ≤ (b2 - a2) / 2 * max (1 / 3 - (a2 + b2) / 2) 0) :
    (mech a1 b1 a2 b2).IsAdmissible (sec51Env ε) := by
  have hE := sec51_standing ε h0 h1'
  have hq : ∀ l ψ, 0 ≤ knownTypeAccept (sec51Env ε) l ψ := fun l ψ => by
    unfold knownTypeAccept; split_ifs <;> norm_num
  refine ⟨fun l _ => ?_, fun l hl l' hl' => ?_, ?_⟩
  · by_cases hl : l = 1 / 3
    · simp only [mech, hl, if_true]
      obtain ⟨ha, hab, hb, hne, hs⟩ := h2
      exact ⟨T2.detTest_test (sec51Env ε) hE measurableSet_Icc (iv_sub ha hab hb),
        measurableSet_singleton _, iv_trust ha hab hb hne hs _ (hq _)⟩
    · simp only [mech, hl, if_false]
      obtain ⟨ha, hab, hb, hne, hs⟩ := h1
      exact ⟨T2.detTest_test (sec51Env ε) hE measurableSet_Icc (iv_sub ha hab hb),
        measurableSet_singleton _, iv_trust ha hab hb hne hs _ (hq _)⟩
  · rw [mech_ap ε h1 h2, mech_ap ε h1 h2]
    simp only [sec51Env, mem_insert_iff, mem_singleton_iff] at hl hl'
    rcases hl with rfl | rfl <;> rcases hl' with rfl | rfl <;> norm_num at hic1 hic2 ⊢
    · exact hic2
    · exact hic1
  · refine (AEStronglyMeasurable.add_measure ?_ ?_)
    · exact aestronglyMeasurable_dirac.smul_measure _
    · exact aestronglyMeasurable_dirac.smul_measure _

lemma mech_value (ε : ℝ) (h0 : 0 < ε) (h1' : ε < 1) {a1 b1 a2 b2 : ℝ} (h1 : Good a1 b1)
    (h2 : Good a2 b2) :
    (mech a1 b1 a2 b2).value (sec51Env ε) =
      (1 - ε) * ((b1 - a1) / 2 * ((a1 + b1) / 2 * (if 0 ≤ 2 / 3 - (a1 + b1) / 2 then 1 else 0))) +
      ε * ((b2 - a2) / 2 * ((a2 + b2) / 2 * (if 0 ≤ 1 / 3 - (a2 + b2) / 2 then 1 else 0))) := by
  unfold Mechanism.value
  rw [show (sec51Env ε).F = ENNReal.ofReal (1 - ε) • Measure.dirac (2 / 3) +
    ENNReal.ofReal ε • Measure.dirac (1 / 3) from rfl, two_int_R ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top, mech_pp ε h1 h2, mech_pp ε h1 h2,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0.le]
  norm_num

end S51
end UnanimousConsent

namespace UnanimousConsent
namespace S51
open PostLib

lemma mech_value' (ε : ℝ) (h0 : 0 < ε) (h1' : ε < 1) {a1 b1 a2 b2 : ℝ} (h1 : Good a1 b1)
    (h2 : Good a2 b2) (hacc1 : 0 ≤ 2 / 3 - (a1 + b1) / 2) (hacc2 : 0 ≤ 1 / 3 - (a2 + b2) / 2) :
    (mech a1 b1 a2 b2).value (sec51Env ε) =
      (1 - ε) * ((b1 - a1) / 2 * ((a1 + b1) / 2)) + ε * ((b2 - a2) / 2 * ((a2 + b2) / 2)) := by
  rw [mech_value ε h0 h1' h1 h2, if_pos hacc1, if_pos hacc2]; ring

lemma menu_facts (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    sec51Menu.IsAdmissible (sec51Env ε) ∧ sec51Menu.value (sec51Env ε) = (1 - ε) / 4 + ε / 12 := by
  have g1 : Good 0 1 := ⟨by norm_num, by norm_num, le_rfl, Or.inl (by norm_num), by norm_num⟩
  have g2 : Good (1 / 12) (7 / 12) :=
    ⟨by norm_num, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
  rw [menu_eq]
  refine ⟨mech_adm ε h0 h1 g1 g2 (by norm_num) (by norm_num), ?_⟩
  rw [mech_value' ε h0 h1 g1 g2 (by norm_num) (by norm_num)]; ring

lemma menu_not_opt (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) : ¬ sec51Menu.IsOptimal (sec51Env ε) := by
  rintro ⟨_, hopt⟩
  set s := ε / 3 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 / 3 := by rw [hs]; linarith
  set w := (1 + s) * (1 + 3 * s) / 4 with hw
  have hw0 : 1 / 4 < w := by rw [hw]; nlinarith
  have hw1 : w < 2 / 3 := by rw [hw]; nlinarith
  have g1 : Good (-s) 1 := ⟨by linarith, by linarith, le_rfl, Or.inl (by linarith), by linarith⟩
  have g2 : Good (1 / 3 - w) (1 / 3 + w) :=
    ⟨by linarith, by linarith, by linarith, Or.inr (by linarith), by linarith⟩
  have e1 : (1 - -s) / 2 = (1 + s) / 2 := by ring
  have e2 : (-s + 1) / 2 = (1 - s) / 2 := by ring
  have e3 : (1 / 3 + w - (1 / 3 - w)) / 2 = w := by ring
  have e4 : (1 / 3 - w + (1 / 3 + w)) / 2 = 1 / 3 := by ring
  have hadm := mech_adm ε h0 h1 g1 g2 (by
      rw [e1, e2, e3, e4, max_eq_left (by norm_num), max_eq_left (by linarith), hw]; nlinarith)
    (by rw [e1, e2, e3, e4, max_eq_right (by linarith)]; norm_num)
  have hv := hopt _ hadm
  rw [mech_value' ε h0 h1 g1 g2 (by rw [e2]; linarith) (by rw [e4]; norm_num), e1, e2, e3, e4,
    (menu_facts ε h0 h1).2] at hv
  rw [hw] at hv
  have : 0 < (ε / 3) * (ε / 3 - (1 - 2 * ε) * (ε / 3) / 4) := by
    apply mul_pos (by positivity); nlinarith
  rw [hs] at hv
  nlinarith

lemma F_real (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) (T : Set ℝ) :
    (sec51Env ε).F.real T = (1 - ε) * T.indicator 1 (2 / 3) + ε * T.indicator 1 (1 / 3) := by
  simp only [sec51Env, measureReal_def, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (by
      apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      simp only [Set.indicator]; split_ifs <;> simp)
    (by
      apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      simp only [Set.indicator]; split_ifs <;> simp),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal h0.le]
  congr 2 <;> simp only [Set.indicator] <;> split_ifs <;> simp

lemma int_v (ε l : ℝ) {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ θ in Icc a b, (sec51Env ε).v θ l ∂(sec51Env ε).G = l * ((b - a) / 2) - (b ^ 2 - a ^ 2) / 4 := by
  rw [show (sec51Env ε).v = fun θ l => l - θ from rfl, show (sec51Env ε).G = uniformPrior from rfl]
  have hi : IntegrableOn (fun x : ℝ => x) (Icc a b) uniformPrior := continuous_id.integrableOn_Icc
  simp only []
  rw [integral_sub (integrable_const l) hi, setIntegral_const, smul_eq_mul,
    unif_real_Icc ha hb hab, unif_int_Icc ha hb hab]
  ring

/-- the positive part of `g` (which changes sign at `c`) bounds its integral over any `S ⊆ Θ`. -/
lemma pos_bound {g : ℝ → ℝ} (hg : Continuous g) {c : ℝ} (hc : -1 ≤ c) (hc1 : c ≤ 1)
    (hpos : ∀ θ, c ≤ θ → 0 ≤ g θ) (hneg : ∀ θ, θ < c → g θ ≤ 0) {S : Set ℝ}
    (hS : MeasurableSet S) (hSs : S ⊆ stateSpace) :
    ∫ θ in S, g θ ∂uniformPrior ≤ ∫ θ in Icc c 1, g θ ∂uniformPrior := by
  have hiΘ : IntegrableOn g stateSpace uniformPrior := hg.integrableOn_Icc
  have hiS : IntegrableOn g S uniformPrior := hiΘ.mono_set hSs
  have hT : MeasurableSet (Icc c 1) := measurableSet_Icc
  have a1 := integral_inter_add_sdiff hT hiS
  have h1 : ∫ θ in S \ Icc c 1, g θ ∂uniformPrior ≤ 0 := by
    apply setIntegral_nonpos (hS.diff hT)
    intro θ hθ
    apply hneg
    by_contra h; push Not at h
    exact hθ.2 ⟨h, (hSs hθ.1).2⟩
  have h2 : ∫ θ in S ∩ Icc c 1, g θ ∂uniformPrior ≤ ∫ θ in Icc c 1, g θ ∂uniformPrior := by
    apply setIntegral_mono_set (hg.integrableOn_Icc)
    · filter_upwards [ae_restrict_mem hT] with θ hθ using hpos θ hθ.1
    · exact Eventually.of_forall (fun θ hθ => hθ.2)
  linarith

lemma J_bound (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 9) (S : Set ℝ) (hS : MeasurableSet S)
    (hSs : S ⊆ stateSpace) : (sec51Env ε).J S ≤ (1 - ε) / 4 := by
  unfold Env.J
  set acc := {l | l ∈ (sec51Env ε).Λ ∧ 0 ≤ ∫ θ in S, (sec51Env ε).v θ l ∂(sec51Env ε).G}
  rw [show (sec51Env ε).u = fun θ => θ from rfl, show (sec51Env ε).G = uniformPrior from rfl]
  simp only []
  set a := ∫ θ in S, θ ∂uniformPrior
  have hf := F_real ε h0 (by linarith) acc
  have hi1 : ∀ x, (acc.indicator (1 : ℝ → ℝ) x) ≤ 1 := fun x => by
    by_cases h : x ∈ acc <;> simp [indicator, h]
  have hi0 : ∀ x, 0 ≤ (acc.indicator (1 : ℝ → ℝ) x) := fun x => by
    by_cases h : x ∈ acc <;> simp [indicator, h]
  have hf0 : 0 ≤ (sec51Env ε).F.real acc := measureReal_nonneg
  have ha4 : a ≤ 1 / 4 := by
    have := pos_bound (g := fun θ => θ) continuous_id (c := 0) (by norm_num) (by norm_num)
      (fun θ h => h) (fun θ h => h.le) hS hSs
    rw [unif_int_Icc (by norm_num) le_rfl (by norm_num)] at this
    linarith
  rcases le_or_gt a 0 with ha | ha
  · nlinarith
  by_cases h13 : (1 / 3 : ℝ) ∈ acc
  · have hacc : 0 ≤ ∫ θ in S, (1 / 3 - θ) ∂uniformPrior := h13.2
    have hiS : IntegrableOn (fun x : ℝ => x) S uniformPrior :=
      (continuous_id.integrableOn_Icc (a := -1) (b := 1)).mono_set hSs
    have hg := pos_bound (g := fun θ => θ / 2 + 1 / 6) (by fun_prop) (c := -1 / 3) (by norm_num)
      (by norm_num) (fun θ h => by linarith) (fun θ h => by linarith) hS hSs
    have e1 : ∫ θ in S, (1 / 3 - θ) ∂uniformPrior = 1 / 3 * uniformPrior.real S - a := by
      rw [integral_sub (integrable_const _) hiS, setIntegral_const, smul_eq_mul]; ring
    have e2 : ∫ θ in S, (θ / 2 + 1 / 6) ∂uniformPrior = a / 2 + 1 / 6 * uniformPrior.real S := by
      rw [integral_add (hiS.div_const 2) (integrable_const _), setIntegral_const, smul_eq_mul,
        integral_div]; ring
    have e3 : ∫ θ in Icc (-1 / 3 : ℝ) 1, (θ / 2 + 1 / 6) ∂uniformPrior = 2 / 9 := by
      have hi2 : IntegrableOn (fun θ : ℝ => θ / 2) (Icc (-1 / 3 : ℝ) 1) uniformPrior :=
        (by fun_prop : Continuous (fun θ : ℝ => θ / 2)).integrableOn_Icc
      rw [integral_add hi2 (integrable_const _),
        setIntegral_const, smul_eq_mul, integral_div, unif_int_Icc (by norm_num) le_rfl
        (by norm_num), unif_real_Icc (by norm_num) le_rfl (by norm_num)]
      norm_num
    rw [e1] at hacc; rw [e2, e3] at hg
    have hF1 : (sec51Env ε).F.real acc ≤ 1 := by
      rw [hf]; nlinarith [hi1 (2 / 3), hi1 (1 / 3), hi0 (2 / 3), hi0 (1 / 3)]
    nlinarith
  · have : acc.indicator (1 : ℝ → ℝ) (1 / 3) = 0 := indicator_of_notMem h13 _
    have hF1 : (sec51Env ε).F.real acc ≤ 1 - ε := by
      rw [hf, this]; nlinarith [hi1 (2 / 3)]
    nlinarith

lemma J_T1 (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) : (sec51Env ε).J sec51T1 = (1 - ε) / 4 := by
  unfold Env.J
  have hacc : {l | l ∈ (sec51Env ε).Λ ∧ 0 ≤ ∫ θ in sec51T1, (sec51Env ε).v θ l ∂(sec51Env ε).G} =
      {2 / 3} := by
    ext l
    simp only [mem_setOf_eq, mem_singleton_iff, sec51T1]
    rw [int_v ε l (by norm_num) (by norm_num) le_rfl]
    simp only [sec51Env, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · norm_num at h
      · rfl
    · rintro rfl; norm_num
  rw [hacc, F_real ε h0 h1]
  rw [show (sec51Env ε).u = fun θ => θ from rfl, show (sec51Env ε).G = uniformPrior from rfl,
    sec51T1, unif_int_Icc (by norm_num) le_rfl (by norm_num)]
  simp [indicator]
  norm_num
  ring

lemma T1_feas (ε : ℝ) : (sec51Env ε).PStarFeasible sec51T1 := by
  refine ⟨measurableSet_Icc, iv_sub (a := 0) (b := 1) (by norm_num) (by norm_num) le_rfl,
    fun _ => ?_⟩
  rw [show (sec51Env ε).u = fun θ => θ from rfl, show (sec51Env ε).G = uniformPrior from rfl,
    sec51T1, iv_compl_int (by norm_num) (by norm_num) le_rfl]
  norm_num

lemma pstar_part (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 9) :
    (sec51Env ε).SolvesPStar sec51T1 ∧ (sec51Env ε).J sec51T1 = (1 - ε) / 4 ∧
      (sec51Env ε).optValue < (1 - ε) / 4 + ε / 12 := by
  have hE := sec51_standing ε h0 (by linarith)
  have hJ := J_T1 ε h0 (by linarith)
  have hsol : (sec51Env ε).SolvesPStar sec51T1 :=
    ⟨T1_feas ε, fun R hR => by rw [hJ]; exact J_bound ε h0 h1 R hR.1 hR.2.1⟩
  refine ⟨hsol, hJ, ?_⟩
  have hopt : (sec51Env ε).optValue = (1 - ε) / 4 := by
    apply le_antisymm
    · refine csSup_le (Set.Nonempty.image _ ⟨sec51T1, hsol.1⟩) ?_
      rintro _ ⟨R, hR, rfl⟩
      rw [← hJ]; exact hsol.2 R hR
    · rw [← hJ]; exact le_csSup (T2.ex_bdd _ hE) ⟨sec51T1, hsol.1, rfl⟩
  rw [hopt]; linarith

end S51
end UnanimousConsent

open UnanimousConsent

theorem solution :
    sec51T1 = thresholdSet 0 ∧
    uniformPrior.real sec51T1 = 1 / 2 ∧ ∫ θ in sec51T1, θ ∂uniformPrior = 1 / 2 * (1 / 2) ∧
    uniformPrior.real sec51T2 = 1 / 4 ∧ ∫ θ in sec51T2, θ ∂uniformPrior = 1 / 4 * (1 / 3) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      (sec51Env ε).Standing ∧ (sec51Env ε).IsSec5 ∧ sec51Menu.IsAdmissible (sec51Env ε) ∧
        sec51Menu.value (sec51Env ε) = (1 - ε) / 4 + ε / 12 ∧
        ¬ sec51Menu.IsOptimal (sec51Env ε)) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (sec51Env ε).SolvesPStar sec51T1 ∧ (sec51Env ε).J sec51T1 = (1 - ε) / 4 ∧
        (sec51Env ε).optValue < (1 - ε) / 4 + ε / 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun ε h0 h1 => ⟨S51.sec51_standing ε h0 h1, S51.sec51_sec5 ε,
    (S51.menu_facts ε h0 h1).1, (S51.menu_facts ε h0 h1).2, S51.menu_not_opt ε h0 h1⟩,
    ⟨1 / 9, by norm_num, fun ε h0 h1 => S51.pstar_part ε h0 h1⟩⟩
  · ext x; simp only [sec51T1, thresholdSet, stateSpace, mem_Icc, mem_inter_iff, mem_Ici]
    constructor
    · intro h; exact ⟨⟨by linarith [h.1], h.2⟩, h.1⟩
    · intro h; exact ⟨h.2, h.1.2⟩
  · rw [sec51T1, unif_real_Icc (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [sec51T1, S51.unif_int_Icc (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [sec51T2, unif_real_Icc (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [sec51T2, S51.unif_int_Icc (by norm_num) (by norm_num) (by norm_num)]; norm_num
