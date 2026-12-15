-- Prove2me | solution 1 for StaticCalendar.virtRev_eq
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:16:38.59707+00:00
-- url     : https://prove2.me/submissions/8b918bb4-8072-4f50-a2e1-f2c4ce78e7be

import Mathlib
import Definitions.hex_d2.hex_33.Def_StaticCalendar_IsLPFeasible
import Definitions.hex_eb.hex_72.Def_StaticCalendar_virtRev

open MeasureTheory
open StaticCalendar

theorem itemDemand_meas {n m : ℕ} (i : Fin n) : Measurable (itemDemand (n := n) (m := m) i) := by
  apply measurable_from_prod_countable_right
  intro S
  show Measurable fun y : Demand n m => ∑ j ∈ pricesOf S i, y (i, j)
  exact Finset.measurable_sum _ fun j _ => measurable_pi_apply (i, j)

theorem period_prob {n m T : ℕ} (I : DemandModel n m) (b : Fin n → ℝ) (x : Assortment n m → ℝ)
    (hx : IsLPFeasible I T b x) : IsProbabilityMeasure (period I x) := by
  constructor
  unfold period
  rw [Measure.finsetSum_apply]
  have : ∀ S ∈ I.family, (ENNReal.ofReal (x S) • (I.D S).map (Prod.mk S)) Set.univ =
      ENNReal.ofReal (x S) := by
    intro S hS
    haveI := I.isProb S hS
    rw [Measure.smul_apply, Measure.map_apply measurable_prodMk_left MeasurableSet.univ]
    simp
  rw [Finset.sum_congr rfl this, ← ENNReal.ofReal_sum_of_nonneg hx.nonneg, hx.sum_one]
  simp

theorem nuItem_nonneg {n m : ℕ} (I : DemandModel n m) (x : Assortment n m → ℝ) (i : Fin n) :
    ∀ᵐ y ∂nuItem I x i, 0 ≤ y := by
  unfold nuItem
  rw [ae_map_iff (p := fun y : ℝ => 0 ≤ y) (itemDemand_meas i).aemeasurable (measurableSet_le measurable_const measurable_id)]
  rw [ae_iff]
  unfold period
  rw [Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro S hS
  have hmeas : MeasurableSet {w : Assortment n m × Demand n m | ¬ 0 ≤ itemDemand i w} :=
    (measurableSet_le measurable_const (itemDemand_meas i)).compl
  rw [Measure.smul_apply, Measure.map_apply measurable_prodMk_left hmeas]
  have h0 : (I.D S) (Prod.mk S ⁻¹' {w : Assortment n m × Demand n m | ¬ 0 ≤ itemDemand i w}) = 0 := by
    have := I.demand_mem S hS
    rw [ae_iff] at this
    apply measure_mono_null _ this
    intro Q hQ
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hQ ⊢
    intro hall
    apply hQ
    unfold itemDemand
    exact Finset.sum_nonneg fun j _ => (hall _).1
  rw [h0, smul_zero]

theorem scalar_step (c a b : ℝ) (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min c a + min (c - min c a) b = min c (a + b) := by
  rcases le_total c a with h | h
  · rw [min_eq_left h, sub_self, min_eq_left hb, min_eq_left (by linarith)]; ring
  · rw [min_eq_right h]
    rcases le_total (c - a) b with h' | h'
    · rw [min_eq_left h', min_eq_left (by linarith)]; ring
    · rw [min_eq_right h', min_eq_right (by linarith)]

theorem path_eq {n : ℕ} (pc : Fin n → ℝ) (k : ℕ) : ∀ (c : Fin n → ℝ) (X : Fin k → Fin n → ℝ),
    (∀ i, 0 ≤ c i) → (∀ t i, 0 ≤ X t i) →
    virtPathRev pc k c X = ∑ i, pc i * min (c i) (∑ t, X t i) := by
  induction k with
  | zero => intro c X hc _; simp [virtPathRev, min_eq_right (hc _)]
  | succ k ih =>
    intro c X hc hX
    rw [virtPathRev, ih (fun i => c i - min (c i) (X 0 i)) (Fin.tail X) (fun i => by
        have := min_le_left (c i) (X 0 i); linarith) (fun t i => hX _ i),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ, ← mul_add]
    simp only [Fin.tail]
    congr 1
    exact scalar_step _ _ _ (hc i) (hX 0 i) (Finset.sum_nonneg fun t _ => hX _ i)

theorem solution {n m T : ℕ} (I : DemandModel n m) (b : Fin n → ℝ) (x : Assortment n m → ℝ)
    (hx : IsLPFeasible I T b x) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (k : ℕ) :
    virtRev I x c k =
      ∑ i, pC I x i * ∫ ω, min (∑ t, ω t) (c i) ∂(Measure.pi fun _ : Fin k => nuItem I x i) := by
  haveI := period_prob I b x hx
  haveI : ∀ i, IsProbabilityMeasure (nuItem I x i) := fun i =>
    Measure.isProbabilityMeasure_map (itemDemand_meas i).aemeasurable
  set P := Measure.pi fun _ : Fin k => Measure.pi fun i : Fin n => nuItem I x i
  have hev : ∀ t i, MeasurePreserving (fun X : Fin k → Fin n → ℝ => X t i) P (nuItem I x i) := by
    intro t i
    exact (measurePreserving_eval (fun i : Fin n => nuItem I x i) i).comp
      (measurePreserving_eval (fun _ : Fin k => Measure.pi fun i : Fin n => nuItem I x i) t)
  have hnn : ∀ᵐ X ∂P, ∀ t i, 0 ≤ X t i := by
    rw [ae_all_iff]; intro t; rw [ae_all_iff]; intro i
    have := nuItem_nonneg I x i
    rw [← (hev t i).map_eq] at this
    exact ae_of_ae_map (hev t i).measurable.aemeasurable this
  have hproj : ∀ i, MeasurePreserving (fun X : Fin k → Fin n → ℝ => fun t => X t i) P
      (Measure.pi fun _ : Fin k => nuItem I x i) := fun i =>
    measurePreserving_pi _ _ fun t => measurePreserving_eval (fun i : Fin n => nuItem I x i) i
  have hint : ∀ i, Integrable (fun X : Fin k → Fin n → ℝ => pC I x i * min (c i) (∑ t, X t i)) P := by
    intro i
    refine Integrable.of_bound ?_ (|pC I x i| * c i) ?_
    · exact (Measurable.const_mul (measurable_const.min
        (Finset.measurable_sum _ fun t _ => (measurable_pi_apply i).comp (measurable_pi_apply t))) _)
        |>.aestronglyMeasurable
    · filter_upwards [hnn] with X hX
      rw [Real.norm_eq_abs, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_of_nonneg (le_min (hc i) (Finset.sum_nonneg fun t _ => hX t i))]
      exact min_le_left _ _
  unfold virtRev
  rw [integral_congr_ae (hnn.mono fun X hX => path_eq (pC I x) k c X hc hX),
    integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  congr 1
  rw [← (hproj i).map_eq, integral_map (hproj i).measurable.aemeasurable]
  · simp_rw [min_comm]
  · exact (Measurable.min (Finset.measurable_sum _ fun t _ => measurable_pi_apply t)
      measurable_const).aestronglyMeasurable
