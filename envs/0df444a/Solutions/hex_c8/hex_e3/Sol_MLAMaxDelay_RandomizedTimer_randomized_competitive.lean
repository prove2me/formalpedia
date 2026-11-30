-- Prove2me | solution 1 for MLAMaxDelay.RandomizedTimer.randomized_competitive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:52:09.747793+00:00
-- url     : https://prove2.me/submissions/df4a945d-4fbe-4345-8064-f2fb30c53f2a

import Theorems.hex_68.hex_66.Thm_MLAMaxDelay_RandomizedTimer_rc_seed_law
import Theorems.hex_48.hex_66.Thm_MLAMaxDelay_RandomizedTimer_rc_timer_causal
import Theorems.hex_4b.hex_db.Thm_MLAMaxDelay_RandomizedTimer_rc_cost_formula
import Theorems.hex_8b.hex_69.Thm_MLAMaxDelay_RandomizedTimer_rc_neg_cost
import Theorems.hex_95.hex_7f.Thm_MLAMaxDelay_RandomizedTimer_rc_greedy_fiber_measurable
import Theorems.hex_ed.hex_13.Thm_MLAMaxDelay_RandomizedTimer_rc_alg_integral
import Theorems.hex_3e.hex_6f.Thm_MLAMaxDelay_RandomizedTimer_rc_optimum_restrict_le
import Theorems.hex_1f.hex_f5.Thm_MLAMaxDelay_RandomizedTimer_partition_optimum

open MeasureTheory MLAMaxDelay.RandomizedTimer

namespace RCMainAux

lemma meas_of_fibers {β : Type} [Countable β] (s : ℝ → β)
    (hs : ∀ b, MeasurableSet {θ | s θ = b}) (F : β → ℝ → ℝ) (hF : ∀ b, Measurable (F b)) :
    Measurable (fun θ => F (s θ) θ) := by
  let _ : MeasurableSpace β := ⊤
  have hsm : Measurable s := measurable_to_countable' (fun x => hs x)
  have h2 : Measurable (fun p : ℝ × β => F p.2 p.1) :=
    measurable_from_prod_countable_left (fun y => hF y)
  exact h2.comp (measurable_id.prodMk hsm)

lemma kappa_nonneg {V : Type} [Fintype V] [DecidableEq V] (T : WeightedTree V) (I : Input V)
    (A : Finset ℕ) : 0 ≤ kappa T I A := by
  unfold kappa spatialWeight
  exact Finset.sum_nonneg (fun v hv => T.nonneg v (Finset.ne_of_mem_erase hv))

lemma intervalRequests_full {V : Type} [Fintype V] [DecidableEq V] (I : Input V) :
    intervalRequests I 0 (epochs I).length = I.requests := by
  classical
  unfold intervalRequests
  ext r
  simp only [Finset.mem_filter, List.drop_zero, Nat.sub_zero, List.take_length,
    and_iff_left_iff_imp]
  intro hr
  unfold epochs
  rw [Finset.mem_sort]
  exact Finset.mem_image_of_mem _ hr

lemma restrict_full {V : Type} (I : Input V) (A : Finset ℕ) (h : A = I.requests) :
    restrictInput I A = I := by
  subst h
  cases I
  simp [restrictInput]

lemma intervalD_full {V : Type} [Fintype V] [DecidableEq V] (T : WeightedTree V) (I : Input V) :
    intervalD T I 0 (epochs I).length = optimumReal T I := by
  unfold intervalD
  rw [restrict_full I _ (intervalRequests_full I)]

end RCMainAux

open RCMainAux in
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) :
    IsProbabilityMeasure seedLaw ∧
    (∀ x : ℝ, seedLaw (Set.Iic x) = ENNReal.ofReal (seedCDF x)) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → Causal (fun I => optTimer T I θ)) ∧
    (∀ I : Input V,
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → Feasible T I (optTimer T I θ)) ∧
      Measurable (fun θ => cost T I (optTimer T I θ)) ∧
      expectedCost T I ≤ ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) * optimum T I) := by
  refine ⟨rc_seed_law.1, rc_seed_law.2, fun θ h0 h1 => rc_timer_causal T θ h0 h1, fun I => ?_⟩
  set J := positiveInput T I with hJ
  set ALG : ℝ → ℝ := fun θ => ((greedyPartition T J θ).map (fun b =>
        intervalD T J b.1 b.2 + θ * intervalC T J b.1 b.2)).sum with hALG
  have hALGm : Measurable ALG := by
    have := meas_of_fibers (fun θ => greedyPartition T J θ)
      (fun P => rc_greedy_fiber_measurable T J P)
      (fun P θ => (P.map (fun b => intervalD T J b.1 b.2 + θ * intervalC T J b.1 b.2)).sum)
      (fun P => by
        induction P with
        | nil => simp
        | cons b P ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (measurable_const.add (measurable_id.mul measurable_const)).add ih)
    exact this
  have hALGnn : ∀ θ, 0 ≤ θ → 0 ≤ ALG θ := by
    intro θ hθ
    simp only [hALG]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
    have h1 : 0 ≤ intervalD T J b.1 b.2 := ENNReal.toReal_nonneg
    have h2 : 0 ≤ intervalC T J b.1 b.2 := kappa_nonneg _ _ _
    positivity
  have hcost : ∀ θ, 0 ≤ θ → cost T I (optTimer T I θ) = ENNReal.ofReal (ALG θ) :=
    fun θ hθ => (rc_cost_formula T I θ hθ).2
  have hg : (fun θ => cost T I (optTimer T I θ)) =
      fun θ => if θ < 0 then cost T I (optTimer T I (-1)) else ENNReal.ofReal (ALG θ) := by
    funext θ
    split_ifs with h
    · exact rc_neg_cost T I θ h
    · exact hcost θ (not_lt.1 h)
  have hmeas : Measurable (fun θ => cost T I (optTimer T I θ)) := by
    rw [hg]
    exact Measurable.ite measurableSet_Iio measurable_const
      (ENNReal.measurable_ofReal.comp hALGm)
  refine ⟨fun θ h0 _ => (rc_cost_formula T I θ h0).1, hmeas, ?_⟩
  -- the bound
  have he1 : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith
  have hd : 0 < Real.exp 1 - 1 := by linarith
  obtain ⟨hint, hle⟩ := rc_alg_integral T J
  have hopt := (partition_optimum T I).2.1
  set dens : ℝ → ENNReal := fun x => ENNReal.ofReal (Real.exp x / (Real.exp 1 - 1)) with hdens
  have hdm : Measurable dens := ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.div_const _)
  have hint' : IntegrableOn (fun θ => Real.exp θ / (Real.exp 1 - 1) * ALG θ) (Set.Icc 0 1) := by
    have := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) zero_le_one).1 hint
    have h2 : IntegrableOn (fun θ => Real.exp θ * ALG θ / (Real.exp 1 - 1)) (Set.Icc 0 1) :=
      Integrable.div_const this _
    have he : (fun θ => Real.exp θ / (Real.exp 1 - 1) * ALG θ) =
        (fun θ => Real.exp θ * ALG θ / (Real.exp 1 - 1)) := by funext θ; ring
    rw [he]; exact h2
  have step1 : expectedCost T I = ∫⁻ θ in Set.Icc (0:ℝ) 1,
      ENNReal.ofReal (Real.exp θ / (Real.exp 1 - 1) * ALG θ) := by
    unfold expectedCost seedLaw
    rw [lintegral_withDensity_eq_lintegral_mul _ hdm hmeas]
    refine setLIntegral_congr_fun measurableSet_Icc (fun θ hθ => ?_)
    simp only [Pi.mul_apply, hdens]
    rw [hcost θ hθ.1, ← ENNReal.ofReal_mul (by positivity)]
  have step2 : ∫⁻ θ in Set.Icc (0:ℝ) 1,
      ENNReal.ofReal (Real.exp θ / (Real.exp 1 - 1) * ALG θ) =
      ENNReal.ofReal (∫ θ in Set.Icc (0:ℝ) 1, Real.exp θ / (Real.exp 1 - 1) * ALG θ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint']
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    have := hALGnn θ hθ.1
    simp only [Pi.zero_apply]
    positivity
  have step3 : ∫ θ in Set.Icc (0:ℝ) 1, Real.exp θ / (Real.exp 1 - 1) * ALG θ =
      (∫ θ in (0:ℝ)..1, Real.exp θ * ALG θ) / (Real.exp 1 - 1) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_div]
    congr 1; funext θ; ring
  have hJopt : optimumReal T J ≤ optimumReal T I := by
    unfold optimumReal
    exact ENNReal.toReal_mono hopt (rc_optimum_restrict_le T I _)
  have hle' : ∫ θ in (0:ℝ)..1, Real.exp θ * ALG θ ≤ Real.exp 1 * optimumReal T I := by
    have := hle
    rw [intervalD_full] at this
    calc _ ≤ _ := this
      _ ≤ _ := mul_le_mul_of_nonneg_left hJopt (Real.exp_pos 1).le
  rw [step1, step2, step3]
  have hoptI : optimum T I = ENNReal.ofReal (optimumReal T I) :=
    (ENNReal.ofReal_toReal hopt).symm
  rw [hoptI, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ hd]
  calc _ ≤ Real.exp 1 * optimumReal T I := hle'
    _ = _ := by field_simp
