-- Prove2me | solution 1 for GMCPBandit.Regret.covariate_count_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:13:05.625139+00:00
-- url     : https://prove2.me/submissions/c3292f2f-9d9d-4ee9-bb0e-c9c06aa9741e

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_52.hex_58.Thm_GMCPBandit_Regret_indep_unit_sum_tails

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma cnt_sum_range_eq_Icc (f : ℕ → ℝ) (T : ℕ) :
    ∑ j ∈ Finset.range T, f (j + 1) = ∑ t ∈ Finset.Icc 1 T, f t := by
  induction T with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

private lemma cnt_prob_V {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) (hVA : IsExplorationCoins P V A) (t : ℕ)
    (ht : 1 ≤ t) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    P (V t ⁻¹' Set.Iic c) = ENNReal.ofReal c := by
  rw [← Measure.map_apply (hVA.measurable_V t ht) measurableSet_Iic,
    hVA.law_V t ht, Measure.restrict_apply measurableSet_Iic]
  have : Set.Iic c ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 c := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hc1⟩
  rw [this, Real.volume_Icc, sub_zero]

end GMCPBandit.Regret

open GMCPBandit.Regret

open Classical in
/-- the number of rounds among `1, …, T` whose covariate falls in a set of probability `≥ p` -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax : ℝ) (X : ℕ → Ω → Fin d → ℝ)
    (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A) (U : Set (Fin d → ℝ))
    (hU : MeasurableSet U) (p : ℝ) (hp : ENNReal.ofReal p ≤ PX U) (T : ℕ) :
    P.real {ω | (((Finset.Icc 1 T).filter (fun s => X s ω ∈ U)).card : ℝ) ≤ p * T / 2} ≤
      Real.exp (-(p * T / 10)) := by
  classical
  set G : (Fin d → ℝ) × (Fin K → ℝ) × ℝ × Fin K → ℝ := fun q => if q.1 ∈ U then 1 else 0 with hG
  have hGm : Measurable G := Measurable.ite (measurable_fst hU) measurable_const measurable_const
  set Y : ℕ → Ω → ℝ := fun j ω => G (X (j + 1) ω, R (j + 1) ω, V (j + 1) ω, A (j + 1) ω) with hY
  have hind : iIndepFun Y P := hprim.iIndep_time.comp (fun _ => G) (fun _ => hGm)
  have hYm : ∀ j, Measurable (Y j) := fun j =>
    hGm.comp ((hprim.measurable_X _ (by omega)).prodMk ((hprim.measurable_R _ (by omega)).prodMk
      ((hprim.coins.measurable_V _ (by omega)).prodMk (hprim.coins.measurable_A _ (by omega)))))
  have h01 : ∀ j ω, 0 ≤ Y j ω ∧ Y j ω ≤ 1 := by
    intro j ω; simp only [hY, hG]; split_ifs <;> norm_num
  have hPXfin : PX U ≠ ⊤ := by
    rw [← hprim.law_X 1 le_rfl]
    have := Measure.isProbabilityMeasure_map (μ := P) (hprim.measurable_X 1 le_rfl).aemeasurable
    exact measure_ne_top _ _
  have hEY : ∀ j, ∫ ω, Y j ω ∂P = (PX U).toReal := by
    intro j
    have hset : Y j = (X (j + 1) ⁻¹' U).indicator 1 := by
      funext ω
      simp only [hY, hG, Set.indicator, Set.mem_preimage, Pi.one_apply]
    have hms : MeasurableSet (X (j + 1) ⁻¹' U) := (hprim.measurable_X _ (by omega)) hU
    rw [hset, integral_indicator_one hms, measureReal_def,
      ← Measure.map_apply (hprim.measurable_X _ (by omega)) hU, hprim.law_X _ (by omega)]
  have hpU : p ≤ (PX U).toReal := by
    by_cases hp0 : p ≤ 0
    · exact hp0.trans ENNReal.toReal_nonneg
    · push Not at hp0
      exact (ENNReal.ofReal_le_iff_le_toReal hPXfin).mp hp
  have hsumE : p * T ≤ ∑ j ∈ Finset.range T, ∫ ω, Y j ω ∂P := by
    simp_rw [hEY]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    nlinarith
  have hcard : ∀ ω, (((Finset.Icc 1 T).filter (fun s => X s ω ∈ U)).card : ℝ) =
      ∑ j ∈ Finset.range T, Y j ω := by
    intro ω
    rw [Finset.card_filter, Nat.cast_sum]
    rw [← cnt_sum_range_eq_Icc (fun s => ((if X s ω ∈ U then 1 else 0 : ℕ) : ℝ)) T]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hY, hG]
    by_cases h : X (j + 1) ω ∈ U
    · simp [h]
    · simp [h]
  have h := (indep_unit_sum_tails P Y hind hYm h01 (Finset.range T)).1 (p * T) hsumE
  simp_rw [hcard]
  exact h

