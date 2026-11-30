-- Prove2me | solution 1 for FoundationsML.ModelSelection.convex_surrogate_bound_tsybakov_noise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:50:11.397126+00:00
-- url     : https://prove2.me/submissions/adfab23a-48ea-4216-9683-56d8c8b170e2

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_04.hex_ff.Thm_FoundationsML_ModelSelection_phi_zero_le_phi_loss_of_disagreement
import Theorems.hex_0d.hex_b5.Thm_FoundationsML_ModelSelection_excess_error_eq_bayes_score_indicator_diff
import Theorems.hex_c9.hex_cf.Thm_FoundationsML_ModelSelection_bayes_score_indicator_diff_eq_abs

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (Φ : ℝ → ℝ)
    (hΦconv : ConvexOn ℝ Set.univ Φ) (hΦmono : Monotone Φ)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η Φ x (hΦstar x) ≤ PhiLossPointwise η Φ x u)
    (hΦstar_int : Integrable (fun x => PhiLossPointwise η Φ x (hΦstar x)) DX)
    (s c : ℝ) (hs : 1 ≤ s) (hc : 0 < c)
    (hbound : ∀ x, |BayesScore η x| ^ s ≤
      c ^ s * (PhiLossPointwise η Φ x 0 - PhiLossPointwise η Φ x (hΦstar x)))
    (B κ : ℝ) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (htsy : ∀ t > 0, DX.real {x | |2 * η x - 1| ≤ t} ≤ B * t ^ κ)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Φ x (h x)) DX) :
    ∀ t > 0, ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      B * t ^ (κ + 1) + (2 * c) ^ s * t ^ (1 - s) *
        (ExpectedPhiLoss DX η Φ h - ExpectedPhiLoss DX η Φ hΦstar) := by
  intro t ht
  set K : ℝ := (2 * c) ^ s * t ^ (1 - s) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  let D : X → Prop := fun x => (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0)
  let Z : X → ℝ := fun x => 2 * |BayesScore η x| * (if D x then (1 : ℝ) else 0)
  have hb_meas : Measurable (fun x => BayesScore η x) := by
    unfold BayesScore; fun_prop
  have hDmeas : MeasurableSet {x | D x} := by
    have h1 : MeasurableSet {x | h x < 0} := measurableSet_lt hh_meas measurable_const
    have h2 : MeasurableSet {x | 0 ≤ BayesScore η x} := measurableSet_le measurable_const hb_meas
    have h3 : MeasurableSet {x | 0 ≤ h x} := measurableSet_le measurable_const hh_meas
    have h4 : MeasurableSet {x | BayesScore η x < 0} := measurableSet_lt hb_meas measurable_const
    exact (h1.inter h2).union (h3.inter h4)
  have hZmeas : Measurable Z := by
    have : Measurable (fun x => if D x then (1 : ℝ) else 0) :=
      Measurable.ite hDmeas measurable_const measurable_const
    exact (measurable_const.mul hb_meas.abs).mul this
  have hb_le : ∀ x, |BayesScore η x| ≤ 1 / 2 := by
    intro x; unfold BayesScore; rw [abs_le]; constructor <;> linarith [(hη x).1, (hη x).2]
  have hZint : Integrable Z DX :=
    Integrable.of_bound hZmeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        have := hb_le x
        have := abs_nonneg (BayesScore η x)
        simp only [Z, Real.norm_eq_abs]
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith)
  have hR : ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) = ∫ x, Z x ∂DX := by
    rw [excess_error_eq_bayes_score_indicator_diff DX η hη_meas hη h hh_meas]
    congr 1; funext x
    have := bayes_score_indicator_diff_eq_abs (h x) (BayesScore η x)
    simp only [Z, D]
    rw [mul_assoc, this]; ring
  set Sm : Set X := {x | |2 * η x - 1| ≤ t} with hSm
  have hSm_meas : MeasurableSet Sm := measurableSet_le (by fun_prop) measurable_const
  have hpt : ∀ x, Z x ≤ Sm.indicator (fun _ => t) x +
      K * (PhiLossPointwise η Φ x (h x) - PhiLossPointwise η Φ x (hΦstar x)) := by
    intro x
    have hex : 0 ≤ PhiLossPointwise η Φ x (h x) - PhiLossPointwise η Φ x (hΦstar x) := by
      linarith [hΦstar_min x (h x)]
    have hKex : 0 ≤ K * (PhiLossPointwise η Φ x (h x) - PhiLossPointwise η Φ x (hΦstar x)) :=
      mul_nonneg hK0 hex
    have hind0 : 0 ≤ Sm.indicator (fun _ => t) x := Set.indicator_nonneg (fun _ _ => ht.le) x
    have h2b : 2 * |BayesScore η x| = |2 * η x - 1| := by
      unfold BayesScore
      rw [show 2 * η x - 1 = 2 * (η x - 1 / 2) by ring, abs_mul, abs_two]
    by_cases hD : D x
    · have hZ : Z x = |2 * η x - 1| := by simp only [Z, if_pos hD, mul_one]; exact h2b
      by_cases hsm : x ∈ Sm
      · rw [Set.indicator_of_mem hsm, hZ]
        have : |2 * η x - 1| ≤ t := hsm
        linarith
      · have hgt : t < |2 * η x - 1| := lt_of_not_ge hsm
        rw [Set.indicator_of_notMem hsm, zero_add, hZ]
        have hdis : h x * BayesScore η x ≤ 0 := by
          rcases hD with ⟨p1, p2⟩ | ⟨p1, p2⟩
          · exact mul_nonpos_of_nonpos_of_nonneg p1.le p2
          · exact mul_nonpos_of_nonneg_of_nonpos p1 p2.le
        have hΦ0 := phi_zero_le_phi_loss_of_disagreement η Φ hΦconv hΦmono x (hη x) (h x) hdis
        have hΦ00 : PhiLossPointwise η Φ x 0 = Φ 0 := by
          simp only [PhiLossPointwise, neg_zero]; ring
        set a := |2 * η x - 1| with hadef
        have hapos : 0 < a := lt_trans ht hgt
        have hsplit : a = a ^ s * a ^ (1 - s) := by
          rw [← Real.rpow_add hapos]; simp
        have hpow : a ^ (1 - s) ≤ t ^ (1 - s) :=
          Real.rpow_le_rpow_of_nonpos ht hgt.le (by linarith)
        have has : a ^ s = 2 ^ s * |BayesScore η x| ^ s := by
          rw [← h2b, Real.mul_rpow (by norm_num) (abs_nonneg _)]
        have hbs : |BayesScore η x| ^ s ≤ c ^ s * (PhiLossPointwise η Φ x (h x) -
            PhiLossPointwise η Φ x (hΦstar x)) := by
          have := hbound x
          rw [hΦ00] at this
          have hcs : 0 < c ^ s := by positivity
          calc |BayesScore η x| ^ s ≤ c ^ s * (Φ 0 - PhiLossPointwise η Φ x (hΦstar x)) := this
            _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ hcs.le; linarith
        have h2s : (0 : ℝ) < 2 ^ s := by positivity
        have has' : a ^ s ≤ (2 * c) ^ s * (PhiLossPointwise η Φ x (h x) -
            PhiLossPointwise η Φ x (hΦstar x)) := by
          rw [has, Real.mul_rpow (by norm_num) hc.le, mul_assoc]
          exact mul_le_mul_of_nonneg_left hbs h2s.le
        rw [hsplit]
        have h1 : 0 ≤ a ^ (1 - s) := by positivity
        calc a ^ s * a ^ (1 - s) ≤ ((2 * c) ^ s * (PhiLossPointwise η Φ x (h x) -
              PhiLossPointwise η Φ x (hΦstar x))) * t ^ (1 - s) :=
              mul_le_mul has' hpow h1 (by positivity)
          _ = K * (PhiLossPointwise η Φ x (h x) - PhiLossPointwise η Φ x (hΦstar x)) := by
              rw [hK]; ring
    · have hZ : Z x = 0 := by simp only [Z, if_neg hD, mul_zero]
      rw [hZ]; linarith
  have hind_int : Integrable (Sm.indicator (fun _ => t)) DX :=
    (integrable_const t).indicator hSm_meas
  have hsub_int : Integrable (fun x => K * (PhiLossPointwise η Φ x (h x) -
      PhiLossPointwise η Φ x (hΦstar x))) DX := (hh_int.sub hΦstar_int).const_mul K
  have hI : ∫ x, Z x ∂DX ≤ ∫ x, (Sm.indicator (fun _ => t) x + K * (PhiLossPointwise η Φ x (h x) -
      PhiLossPointwise η Φ x (hΦstar x))) ∂DX := integral_mono hZint (hind_int.add hsub_int) hpt
  rw [integral_add hind_int hsub_int, integral_indicator_const _ hSm_meas,
    integral_const_mul, integral_sub hh_int hΦstar_int] at hI
  rw [hR]
  unfold ExpectedPhiLoss
  have hsm := htsy t ht
  have : DX.real Sm • t ≤ B * t ^ (κ + 1) := by
    rw [smul_eq_mul, Real.rpow_add ht, Real.rpow_one]
    have := mul_le_mul_of_nonneg_right hsm ht.le
    linarith
  linarith
