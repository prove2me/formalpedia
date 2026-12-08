-- Prove2me | solution 1 for Helfgott.sum_arcs_eq_integral_Farc_book_v2
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T08:10:04.827576+00:00
-- url     : https://prove2.me/submissions/d72736a4-2aef-4b37-b638-eaf6ac759770

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
import Theorems.hex_e6.hex_69.Thm_Helfgott_integrable_expSum_sq_book

open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott


lemma dist_coe_coe_eq_abs {β c : ℝ} (h : |β - c| ≤ 1 / 2) :
    dist (((β : ℝ)) : AddCircle (1 : ℝ)) (((c : ℝ)) : AddCircle (1 : ℝ)) = |β - c| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact (AddCircle.norm_coe_eq_abs_iff (p := 1) one_ne_zero).2 (by simpa using h)

lemma mem_ball_coe_iff {β c w : ℝ} (hβ : |β - c| ≤ 1 / 2) :
    (((β : ℝ)) : AddCircle (1 : ℝ)) ∈ Metric.ball (((c : ℝ)) : AddCircle (1 : ℝ)) w ↔ |β - c| < w := by
  rw [Metric.mem_ball, dist_coe_coe_eq_abs hβ]

lemma integral_circle_eq_period {t : ℝ} {h : AddCircle (1 : ℝ) → ℝ}
    (hh : AEStronglyMeasurable h) :
    ∫ α, h α = ∫ β in Ioc t (t + 1), h (((β : ℝ)) : AddCircle (1 : ℝ)) := by
  have hp : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Ioc t (t + 1))) := AddCircle.measurePreserving_mk (T := 1) t
  have hh' : AEStronglyMeasurable h
      (Measure.map ((↑) : ℝ → AddCircle (1 : ℝ)) (volume.restrict (Ioc t (t + 1)))) := by
    rw [hp.map_eq]
    exact hh
  rw [← hp.map_eq]
  exact integral_map hp.measurable.aemeasurable hh'

theorem integral_ball_eq {c w : ℝ} (hw : 0 ≤ w) (hw2 : w ≤ 1 / 2)
    {g : AddCircle (1 : ℝ) → ℝ} (hg : Integrable g) :
    ∫ α in Metric.ball (((c : ℝ)) : AddCircle (1 : ℝ)) w, g α
      = ∫ γ in Ioo (-w) w, g (((c + γ : ℝ)) : AddCircle (1 : ℝ)) := by
  classical
  have hmeas : MeasurableSet (Metric.ball (((c : ℝ)) : AddCircle (1 : ℝ)) w) :=
    Metric.isOpen_ball.measurableSet
  have hind : AEStronglyMeasurable ((Metric.ball (((c : ℝ)) : AddCircle (1 : ℝ)) w).indicator g) :=
    hg.aestronglyMeasurable.indicator hmeas
  have step1 : ∫ α in Metric.ball (((c : ℝ)) : AddCircle (1 : ℝ)) w, g α
      = ∫ α, (Metric.ball (((c : ℝ)) : AddCircle (1 : ℝ)) w).indicator g α := by
    rw [integral_indicator hmeas]
  have step2 : ∫ α, (Metric.ball (((c : ℝ)) : AddCircle (1 : ℝ)) w).indicator g α
      = ∫ β in Ioc (c - 1 / 2) (c + 1 / 2),
          (Metric.ball (((c : ℝ)) : AddCircle (1 : ℝ)) w).indicator g (((β : ℝ)) : AddCircle (1 : ℝ)) := by
    have hp : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
        (volume.restrict (Ioc (c - 1 / 2) (c - 1 / 2 + 1))) :=
      AddCircle.measurePreserving_mk (T := 1) (c - 1 / 2)
    have hind' : AEStronglyMeasurable
        ((Metric.ball (((c : ℝ)) : AddCircle (1 : ℝ)) w).indicator g)
        (Measure.map ((↑) : ℝ → AddCircle (1 : ℝ))
          (volume.restrict (Ioc (c - 1 / 2) (c - 1 / 2 + 1)))) := by
      rw [hp.map_eq]
      exact hind
    have hEq : ∫ α, (Metric.ball (((c : ℝ)) : AddCircle (1 : ℝ)) w).indicator g α
        = ∫ β, (Metric.ball (((c : ℝ)) : AddCircle (1 : ℝ)) w).indicator g
            (((β : ℝ)) : AddCircle (1 : ℝ))
          ∂(volume.restrict (Ioc (c - 1 / 2) (c - 1 / 2 + 1))) := by
      conv_lhs => rw [← hp.map_eq]
      exact integral_map (f := (Metric.ball (((c : ℝ)) : AddCircle (1 : ℝ)) w).indicator g)
        hp.measurable.aemeasurable hind'
    rw [hEq, show c - 1 / 2 + 1 = (c + 1 / 2 : ℝ) from by ring]
  have step3 : ∫ β in Ioc (c - 1 / 2) (c + 1 / 2),
        (Metric.ball (((c : ℝ)) : AddCircle (1 : ℝ)) w).indicator g (((β : ℝ)) : AddCircle (1 : ℝ))
      = ∫ β in Ioc (c - 1 / 2) (c + 1 / 2),
        (Ioo (c - w) (c + w)).indicator (fun β => g (((β : ℝ)) : AddCircle (1 : ℝ))) β := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun β hβ => ?_)
    have hβ1 : c - 1 / 2 < β := hβ.1
    have hβ2 : β ≤ c + 1 / 2 := hβ.2
    have hbc : |β - c| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    have hiff : (((β : ℝ)) : AddCircle (1 : ℝ)) ∈ Metric.ball (((c : ℝ)) : AddCircle (1 : ℝ)) w
        ↔ β ∈ Ioo (c - w) (c + w) := by
      rw [mem_ball_coe_iff hbc, Set.mem_Ioo, abs_lt]
      constructor
      · rintro ⟨h1, h2⟩
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        constructor <;> linarith
    simp only [Set.indicator_apply]
    by_cases h : (((β : ℝ)) : AddCircle (1 : ℝ)) ∈ Metric.ball (((c : ℝ)) : AddCircle (1 : ℝ)) w
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (fun hh => h (hiff.2 hh))]
  have step4 : ∫ β in Ioc (c - 1 / 2) (c + 1 / 2),
        (Ioo (c - w) (c + w)).indicator (fun β => g (((β : ℝ)) : AddCircle (1 : ℝ))) β
      = ∫ β in Ioo (c - w) (c + w), g (((β : ℝ)) : AddCircle (1 : ℝ)) := by
    rw [← integral_indicator measurableSet_Ioc]
    have hcongr : ∀ β, (Ioc (c - 1 / 2) (c + 1 / 2)).indicator
          ((Ioo (c - w) (c + w)).indicator (fun β => g (((β : ℝ)) : AddCircle (1 : ℝ)))) β
        = (Ioo (c - w) (c + w)).indicator (fun β => g (((β : ℝ)) : AddCircle (1 : ℝ))) β := by
      intro β
      simp only [Set.indicator_apply]
      by_cases h : β ∈ Ioo (c - w) (c + w)
      · have hin : β ∈ Ioc (c - 1 / 2) (c + 1 / 2) := by
          rw [Set.mem_Ioo] at h
          rw [Set.mem_Ioc]
          constructor <;> linarith
        rw [if_pos hin, if_pos h]
      · simp only [Set.indicator_apply, if_neg h]
        split_ifs <;> rfl
    rw [integral_congr_ae (Filter.Eventually.of_forall hcongr), integral_indicator measurableSet_Ioo]
  have step5 : ∫ β in Ioo (c - w) (c + w), g (((β : ℝ)) : AddCircle (1 : ℝ))
      = ∫ γ in Ioo (-w) w, g (((c + γ : ℝ)) : AddCircle (1 : ℝ)) := by
    calc ∫ β in Ioo (c - w) (c + w), g (((β : ℝ)) : AddCircle (1 : ℝ))
        = ∫ β, (Ioo (c - w) (c + w)).indicator (fun β => g (((β : ℝ)) : AddCircle (1 : ℝ))) β :=
          (integral_indicator measurableSet_Ioo).symm
      _ = ∫ γ, (Ioo (c - w) (c + w)).indicator
            (fun β => g (((β : ℝ)) : AddCircle (1 : ℝ))) (c + γ) :=
          (integral_add_left_eq_self _ c).symm
      _ = ∫ γ, (Ioo (-w) w).indicator (fun γ => g (((c + γ : ℝ)) : AddCircle (1 : ℝ))) γ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun γ => ?_)
          simp only [Set.indicator_apply]
          have hiff : c + γ ∈ Ioo (c - w) (c + w) ↔ γ ∈ Ioo (-w) w := by
            rw [Set.mem_Ioo, Set.mem_Ioo]
            constructor
            · rintro ⟨h1, h2⟩
              constructor <;> linarith
            · rintro ⟨h1, h2⟩
              constructor <;> linarith
          by_cases h : γ ∈ Ioo (-w) w
          · rw [if_pos (hiff.2 h), if_pos h]
          · rw [if_neg (fun hh => h (hiff.1 hh)), if_neg h]
      _ = ∫ γ in Ioo (-w) w, g (((c + γ : ℝ)) : AddCircle (1 : ℝ)) :=
          integral_indicator measurableSet_Ioo
  rw [step1, step2, step3, step4, step5]


lemma one_le_qt {q : ℕ} (hq : 1 ≤ q) : 1 ≤ qt q := by
  unfold qt
  split_ifs with h
  · exact hq
  · omega

lemma qt_pos {q : ℕ} (hq : 1 ≤ q) : (0 : ℝ) < qt q := by
  have := one_le_qt hq
  exact_mod_cast (by omega : 0 < qt q)

lemma wrad_le_half {δ₀ R x : ℝ} (hδ₀ : 0 < δ₀) (hR : 0 < R) (hx : 0 < x)
    (hsmall : δ₀ * R ≤ x / 2) {q : ℕ} (hq : 1 ≤ q) : wrad δ₀ R x q ≤ 1 / 2 := by
  have hqt : (1 : ℝ) ≤ qt q := by exact_mod_cast one_le_qt hq
  have hpos : (0 : ℝ) < qt q * x := by
    have := qt_pos hq; positivity
  rw [wrad, div_le_iff₀ hpos]
  have h1 : δ₀ * R * 2 ≤ x := by linarith
  nlinarith [hqt, hx, hδ₀, hR]

lemma wrad_nonneg {δ₀ R x : ℝ} (hδ₀ : 0 ≤ δ₀) (hR : 0 ≤ R) (hx : 0 < x) (q : ℕ) :
    0 ≤ wrad δ₀ R x q := by
  unfold wrad
  have : (0 : ℝ) ≤ qt q := by
    unfold qt; split_ifs <;> positivity
  positivity

theorem arc_integral_eq_interval {δ₀ R x : ℝ} (hδ₀ : 0 < δ₀) (hR : 0 < R) (hx : 0 < x)
    (hsmall : δ₀ * R ≤ x / 2) {a : ℕ → ℂ}
    (hf : Integrable (fun α : AddCircle (1 : ℝ) => ‖expSum a α‖ ^ 2))
    {q b : ℕ} (hq : 1 ≤ q) :
    ∫ α in arc δ₀ R x q b, ‖expSum a α‖ ^ 2
      = ∫ γ in Ioo (-(wrad δ₀ R x q)) (wrad δ₀ R x q),
          ‖expSum a ((((((b : ℝ) / q) + γ : ℝ))) : AddCircle (1 : ℝ))‖ ^ 2 := by
  have hball : arc δ₀ R x q b
      = Metric.ball (((b : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) (wrad δ₀ R x q) := by
    ext α
    simp only [Set.mem_setOf_eq, Metric.mem_ball, arc, dist_comm]
  rw [hball]
  exact integral_ball_eq (wrad_nonneg hδ₀.le hR.le hx q)
    (wrad_le_half hδ₀ hR hx hsmall hq) hf


lemma continuous_expSum {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) : Continuous (expSum a) := by
  have hf : ∀ n : ℕ, Continuous (fun α : AddCircle (1 : ℝ) => a n * (fourier (n : ℤ) α : ℂ)) :=
    fun n => by fun_prop
  have h := continuous_tsum hf ha (fun n α => by
    have hle : ‖a n * (fourier (n : ℤ) α : ℂ)‖ ≤ ‖a n‖ := by
      have hz : ‖(fourier (n : ℤ) α : ℂ)‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
      rw [norm_mul, hz, mul_one]
    exact hle)
  have key : (fun x : AddCircle (1 : ℝ) => ∑' n : ℕ,
      a n * (fourier (n : ℤ) : AddCircle (1 : ℝ) → ℂ) x) = expSum a := by
    funext x
    simp only [expSum]
  rw [← key]
  exact h

lemma continuous_expSum_sq {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) (q : ℕ) :
    Continuous fun β : ℝ =>
      ∑ b ∈ Bset q, ‖expSum a ((((((b : ℝ) / (q : ℝ)) + β : ℝ))) : AddCircle (1 : ℝ))‖ ^ 2 := by
  have h1 := continuous_expSum ha
  refine continuous_finset_sum _ (fun b _ => ?_)
  have h2 : Continuous (fun β : ℝ => ((((((b : ℝ) / (q : ℝ)) + β : ℝ))) : AddCircle (1 : ℝ))) := by
    fun_prop
  exact (h1.comp h2).norm.pow 2


open MeasureTheory Filter Set

lemma setIntegral_trunc {W w : ℝ} (hwW : w ≤ W) {S : ℝ → ℝ} :
    ∫ β in Ioo (-W) W, (if |β| < w then S β else 0) = ∫ γ in Ioo (-w) w, S γ := by
  have heq : ∀ β : ℝ, (if |β| < w then S β else 0) = (Ioo (-w) w).indicator S β := by
    intro β
    have hmem : (β ∈ Ioo (-w) w) ↔ |β| < w := by rw [Set.mem_Ioo, abs_lt]
    by_cases h : |β| < w
    · rw [if_pos h, Set.indicator_of_mem (hmem.2 h)]
    · rw [if_neg h, Set.indicator_of_notMem (fun hb => h (hmem.1 hb))]
  have h1 : ∫ β in Ioo (-W) W, (if |β| < w then S β else 0)
      = ∫ β in Ioo (-W) W, (Ioo (-w) w).indicator S β :=
    integral_congr_ae (Filter.Eventually.of_forall heq)
  have h2 : ∫ β in Ioo (-W) W, (Ioo (-w) w).indicator S β
      = ∫ β, (Ioo (-W) W).indicator ((Ioo (-w) w).indicator S) β := by
    rw [← integral_indicator (s := Ioo (-W) W) (f := (Ioo (-w) w).indicator S) measurableSet_Ioo]
  have h3 : ∫ β, (Ioo (-W) W).indicator ((Ioo (-w) w).indicator S) β
      = ∫ β, (Ioo (-w) w).indicator S β := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro β
    by_cases h1 : β ∈ Ioo (-w) w
    · have h2 : β ∈ Ioo (-W) W :=
        ⟨by have := (Set.mem_Ioo.1 h1).1; linarith,
         by have := (Set.mem_Ioo.1 h1).2; linarith⟩
      rw [Set.indicator_of_mem h2, Set.indicator_of_mem h1]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : β ∈ Ioo (-W) W
      · rw [Set.indicator_of_mem h2, Set.indicator_of_notMem h1]
      · rw [Set.indicator_of_notMem h2]
  have h4 : ∫ β, (Ioo (-w) w).indicator S β = ∫ γ in Ioo (-w) w, S γ :=
    integral_indicator (s := Ioo (-w) w) (f := S) measurableSet_Ioo
  rw [h1, h2, h3, h4]

lemma wrad_le_gen {δ₀ R x : ℝ} (hδ₀ : 0 < δ₀) (hR : 0 < R) (hx : 0 < x) {q : ℕ}
    (hq : 1 ≤ q) : wrad δ₀ R x q ≤ δ₀ * R / x := by
  have hqt : (1 : ℝ) ≤ qt q := by exact_mod_cast one_le_qt hq
  unfold wrad
  refine div_le_div_of_nonneg_left (by positivity) hx ?_
  nlinarith [hqt, hx]

lemma integrable_ite_abs_lt {T : ℝ → ℝ} (hT : Continuous T) (w : ℝ) :
    Integrable (fun β : ℝ => if |β| < w then T β else 0) := by
  have heq : (fun β : ℝ => if |β| < w then T β else 0) = (Ioo (-w) w).indicator T := by
    funext β
    simp only [Set.indicator_apply, Set.mem_Ioo, abs_lt]
  rw [heq, integrable_indicator_iff measurableSet_Ioo]
  exact (hT.integrableOn_Icc (a := -w) (b := w)).mono_set Ioo_subset_Icc_self

theorem Farc_integral_eq_sum {δ₀ R x : ℝ} (hδ₀ : 0 < δ₀) (hR : 0 < R) (hx : 0 < x)
    (hsmall : δ₀ * R ≤ x / 2) {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    ∫ β in Ioo (-(δ₀ * R / x)) (δ₀ * R / x), Farc a δ₀ R x β
      = ∑ q ∈ Qset R, ∑ b ∈ Bset q,
          ∫ γ in Ioo (-(wrad δ₀ R x q)) (wrad δ₀ R x q),
            ‖expSum a ((((((b : ℝ) / (q : ℝ)) + γ : ℝ))) : AddCircle (1 : ℝ))‖ ^ 2 := by
  classical
  unfold Farc
  have hInt : ∀ (q : ℕ), q ∈ Qset R → Integrable (fun β : ℝ =>
      if |β| < wrad δ₀ R x q then
        ∑ b ∈ Bset q, ‖expSum a ((((((b : ℝ) / (q : ℝ)) + β : ℝ))) : AddCircle (1 : ℝ))‖ ^ 2
      else 0) := fun (q : ℕ) _ => integrable_ite_abs_lt (continuous_expSum_sq ha q) _
  rw [integral_finsetSum (Qset R) (f := fun (q : ℕ) (β : ℝ) =>
      if |β| < wrad δ₀ R x q then
        ∑ b ∈ Bset q, ‖expSum a ((((((b : ℝ) / (q : ℝ)) + β : ℝ))) : AddCircle (1 : ℝ))‖ ^ 2
      else 0) (fun (q : ℕ) (hq : q ∈ Qset R) => (hInt q hq).mono_measure Measure.restrict_le_self)]
  refine Finset.sum_congr rfl (fun (q : ℕ) (hq : q ∈ Qset R) => ?_)
  have hq1 : 1 ≤ q := (Finset.mem_Icc.1 (Finset.mem_filter.1 hq).1).1
  have hwle : wrad δ₀ R x q ≤ δ₀ * R / x := wrad_le_gen hδ₀ hR hx hq1
  rw [setIntegral_trunc (S := fun γ : ℝ =>
      ∑ b ∈ Bset q, ‖expSum a ((((((b : ℝ) / (q : ℝ)) + γ : ℝ))) : AddCircle (1 : ℝ))‖ ^ 2) hwle]
  trace_state
  have hIntb : ∀ (b : ℕ), b ∈ Bset q → IntegrableOn (fun γ : ℝ =>
      ‖expSum a ((((((b : ℝ) / (q : ℝ)) + γ : ℝ))) : AddCircle (1 : ℝ))‖ ^ 2)
      (Ioo (-(wrad δ₀ R x q)) (wrad δ₀ R x q)) := by
    intro (b : ℕ) _
    have hc : Continuous (fun γ : ℝ =>
        ‖expSum a ((((((b : ℝ) / (q : ℝ)) + γ : ℝ))) : AddCircle (1 : ℝ))‖ ^ 2) := by
      have h1 := continuous_expSum ha
      have h2 : Continuous (fun γ : ℝ => ((((((b : ℝ) / (q : ℝ)) + γ : ℝ))) : AddCircle (1 : ℝ))) := by
        fun_prop
      exact (h1.comp h2).norm.pow 2
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [integral_finsetSum (Bset q) (f := fun (b : ℕ) (γ : ℝ) =>
      ‖expSum a ((((((b : ℝ) / (q : ℝ)) + γ : ℝ))) : AddCircle (1 : ℝ))‖ ^ 2)
    (fun (b : ℕ) (hb : b ∈ Bset q) => hIntb b hb)]

end Helfgott

open Helfgott MeasureTheory Set Finset

theorem solution {δ₀ R x : ℝ} (hx : 0 < x) (hδ₀ : 0 < δ₀) (hR : 0 < R)
    (hsmall : δ₀ * R ≤ x / 2) {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    (∑ q ∈ Qset R, ∑ b ∈ Bset q, ∫ α in arc δ₀ R x q b, ‖expSum a α‖ ^ 2)
      = ∫ β in Ioo (-(δ₀ * R / x)) (δ₀ * R / x), Farc a δ₀ R x β := by
  have hf : Integrable (fun α : AddCircle (1 : ℝ) => ‖expSum a α‖ ^ 2) := by
    have h := integrable_expSum_sq_book (a := a) ha
    have h2 := h.smul_measure (ENNReal.ofReal_ne_top (r := 1))
    simpa [AddCircle.volume_eq_smul_haarAddCircle] using h2
  have hstep : (∑ q ∈ Qset R, ∑ b ∈ Bset q,
        ∫ α in arc δ₀ R x q b, ‖expSum a α‖ ^ 2)
      = ∑ q ∈ Qset R, ∑ b ∈ Bset q,
          ∫ γ in Ioo (-(wrad δ₀ R x q)) (wrad δ₀ R x q),
            ‖expSum a ((((((b : ℝ) / q) + γ : ℝ))) : AddCircle (1 : ℝ))‖ ^ 2 := by
    refine Finset.sum_congr rfl (fun (q : ℕ) (hq : q ∈ Qset R) => ?_)
    have hq1 : 1 ≤ q := (Finset.mem_Icc.1 (Finset.mem_filter.1 hq).1).1
    refine Finset.sum_congr rfl (fun (b : ℕ) (hb : b ∈ Bset q) => ?_)
    exact arc_integral_eq_interval hδ₀ hR hx hsmall hf hq1
  rw [hstep, ← Farc_integral_eq_sum hδ₀ hR hx hsmall ha]
