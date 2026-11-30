-- Prove2me | solution 1 for FoundationsML.ModelSelection.plugin_excess_error_tsybakov_sup_norm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:55:45.643019+00:00
-- url     : https://prove2.me/submissions/623ca957-e4d8-4ba9-9ab4-68cb5ecb6009

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_0d.hex_b5.Thm_FoundationsML_ModelSelection_excess_error_eq_bayes_score_indicator_diff
import Theorems.hex_c9.hex_cf.Thm_FoundationsML_ModelSelection_bayes_score_indicator_diff_eq_abs

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (B κ : ℝ) (htsy : ∀ t > 0, DX.real {x | |2 * η x - 1| ≤ t} ≤ B * t ^ κ)
    (h : X → ℝ) (hh_meas : Measurable h)
    (ε : ℝ) (hε : 0 < ε) (hclose : ∀ x, |h x - (2 * η x - 1)| ≤ ε) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤ B * ε ^ (κ + 1) := by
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
  set Sm : Set X := {x | |2 * η x - 1| ≤ ε} with hSm
  have hSm_meas : MeasurableSet Sm := measurableSet_le (by fun_prop) measurable_const
  have hpt : ∀ x, Z x ≤ Sm.indicator (fun _ => ε) x := by
    intro x
    have e : 2 * η x - 1 = 2 * BayesScore η x := by unfold BayesScore; ring
    have hc := hclose x
    rw [e] at hc
    by_cases hD : D x
    · have hZ : Z x = |2 * BayesScore η x| := by
        simp only [Z, if_pos hD, mul_one]; rw [abs_mul, abs_two]
      have hle : |2 * BayesScore η x| ≤ ε := by
        rcases hD with ⟨p1, p2⟩ | ⟨p1, p2⟩
        · rw [abs_of_nonneg (by linarith)]
          rw [abs_le] at hc; linarith
        · rw [abs_of_neg (by linarith)]
          rw [abs_le] at hc; linarith
      have hs : x ∈ Sm := by
        show |2 * η x - 1| ≤ ε
        rw [e]; exact hle
      rw [Set.indicator_of_mem hs, hZ]; exact hle
    · have hZ : Z x = 0 := by simp only [Z, if_neg hD, mul_zero]
      rw [hZ]; exact Set.indicator_nonneg (fun _ _ => hε.le) x
  have hind_int : Integrable (Sm.indicator (fun _ => ε)) DX :=
    (integrable_const ε).indicator hSm_meas
  have hI : ∫ x, Z x ∂DX ≤ ∫ x, Sm.indicator (fun _ => ε) x ∂DX := integral_mono hZint hind_int hpt
  rw [integral_indicator_const _ hSm_meas, smul_eq_mul] at hI
  have hsm := htsy ε hε
  rw [hR, Real.rpow_add hε, Real.rpow_one]
  have := mul_le_mul_of_nonneg_right hsm hε.le
  linarith
