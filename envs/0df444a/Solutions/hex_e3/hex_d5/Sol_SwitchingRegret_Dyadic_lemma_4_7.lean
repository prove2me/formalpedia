-- Prove2me | solution 1 for SwitchingRegret.Dyadic.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:06:01.391335+00:00
-- url     : https://prove2.me/submissions/2dd16334-dfa3-4d71-b969-81a8c7663b25

import Theorems.hex_b9.hex_33.Thm_SwitchingRegret_Dyadic_lemma_4_5
import Theorems.hex_66.hex_7f.Thm_SwitchingRegret_Dyadic_lemma_4_6
import Theorems.hex_fa.hex_79.Thm_SwitchingRegret_Dyadic_cont_invariants
import Theorems.hex_1d.hex_aa.Thm_SwitchingRegret_Dyadic_cont_measurable
import Theorems.hex_bc.hex_f9.Thm_SwitchingRegret_Dyadic_constants_facts

open MeasureTheory

namespace SwitchingRegret.Dyadic.L45

open SwitchingRegret.Dyadic

theorem L45_uniform01_prob : IsProbabilityMeasure uniform01 := ⟨by simp [uniform01]⟩

theorem L45_negCredit_le {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T)
    (b : ℝ) (hb0 : 0 ≤ b) (h : ∀ n ∈ Finset.Icc tau T, -continuationCredit ell j tau xi n ≤ b) :
    negativeCredit ell j tau xi ≤ b := by
  unfold negativeCredit
  apply Finset.max'_le
  intro y hy
  rw [Finset.mem_insert, Finset.mem_image] at hy
  rcases hy with rfl | ⟨n, hn, rfl⟩
  · exact hb0
  · exact max_le hb0 (h n hn)

theorem L45_negCredit_nonneg {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T) :
    0 ≤ negativeCredit ell j tau xi := by
  unfold negativeCredit
  exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

theorem L45_credit_bound {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (xi : EpochSeed T) (n : ℕ) (hn : n ∈ Finset.Icc tau T) :
    -continuationCredit ell j tau xi n ≤ T := by
  have hb : ∀ t ∈ Finset.Icc tau n,
      |creditSample (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm)| ≤ 1 := by
    intro t ht
    have ht' : t ∈ Finset.Icc tau T := by
      rw [Finset.mem_Icc] at ht hn ⊢; omega
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ :=
      cont_invariants hK hT ell hell j tau hj htau xi t ht'
    exact h
  have h1 : |continuationCredit ell j tau xi n| ≤ ((Finset.Icc tau n).card : ℝ) := by
    unfold continuationCredit
    calc _ ≤ ∑ t ∈ Finset.Icc tau n,
          |creditSample (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.Icc tau n, (1 : ℝ) := Finset.sum_le_sum hb
      _ = _ := by simp
  have h2 : (Finset.Icc tau n).card ≤ T := by
    rw [Nat.card_Icc]; rw [Finset.mem_Icc] at hn htau; omega
  have h3 : ((Finset.Icc tau n).card : ℝ) ≤ T := by exact_mod_cast h2
  have := neg_abs_le (continuationCredit ell j tau xi n)
  linarith

end SwitchingRegret.Dyadic.L45

open SwitchingRegret.Dyadic SwitchingRegret.Dyadic.L45

theorem solution
    {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T) :
    Integrable (negativeCredit ell j tau) (epochLaw T) ∧
      (∫ xi, negativeCredit ell j tau xi ∂epochLaw T) ≤ (K : ℝ) * T * eta K T j := by
  haveI := L45_uniform01_prob
  haveI : IsProbabilityMeasure (epochLaw T) := by unfold epochLaw; infer_instance
  have hT1 : 1 ≤ T := by omega
  have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
  have hK0 : 0 < K := by omega
  set u0 : ℕ → Fin K := fun _ => ⟨0, hK0⟩
  have hu0 : switches T u0 ≤ 0 := by
    simp [switches, u0]
  obtain ⟨hCm, -, -, -, -, hWm, hGm, hNCm, -⟩ := cont_measurable (T := T) ell u0 j tau
  obtain ⟨hGint, hGle⟩ := lemma_4_6 hK hT j tau hj htau
  -- integrability of the negative credit
  have hNCint : Integrable (negativeCredit ell j tau) (epochLaw T) := by
    refine Integrable.of_bound hNCm.aestronglyMeasurable T (Filter.Eventually.of_forall ?_)
    intro xi
    rw [Real.norm_eq_abs, abs_of_nonneg (L45_negCredit_nonneg ell j tau xi)]
    exact L45_negCredit_le ell j tau xi T (by positivity)
      (fun n hn => L45_credit_bound hK hT ell hell j tau hj htau xi n hn)
  refine ⟨hNCint, ?_⟩
  -- the failure events of Lemma 4.5
  set Ev : ℕ → Set (EpochSeed T) := fun n => {xi | (3 / 4 : ℝ) * W ell u0 j tau xi n -
      (K : ℝ) * T * eta K T j / 2 - 4 * Gamma K T j tau xi > continuationCredit ell j tau xi n}
    with hEvdef
  have hEvm : ∀ n, MeasurableSet (Ev n) := fun n =>
    measurableSet_lt (hCm n) ((((hWm n).const_mul _).sub measurable_const).sub (hGm.const_mul _))
  set Bad := ⋃ n ∈ Finset.Icc tau T, Ev n with hBad
  have hBadm : MeasurableSet Bad := Finset.measurableSet_biUnion _ (fun n _ => hEvm n)
  have hEvle : ∀ n ∈ Finset.Icc tau T, epochLaw T (Ev n) ≤ ENNReal.ofReal (delta0 T) := by
    intro n hn
    exact lemma_4_5 hK hT ell hell 0 (by omega) u0 hu0 j tau hj htau n hn
  have hTr : (3 : ℝ) ≤ T := by
    have : 3 ≤ T := by omega
    exact_mod_cast this
  have hδ0 : 0 ≤ delta0 T := by unfold delta0; positivity
  have hBadle : (epochLaw T).real Bad ≤ T * delta0 T := by
    have h1 : epochLaw T Bad ≤ ∑ n ∈ Finset.Icc tau T, ENNReal.ofReal (delta0 T) :=
      le_trans (measure_biUnion_finset_le _ _) (Finset.sum_le_sum hEvle)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard : (Finset.Icc tau T).card ≤ T := by
      rw [Nat.card_Icc]; rw [Finset.mem_Icc] at htau; omega
    have h2 : ((Finset.Icc tau T).card : ENNReal) * ENNReal.ofReal (delta0 T) =
        ENNReal.ofReal (((Finset.Icc tau T).card : ℝ) * delta0 T) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    rw [h2] at h1
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (by positivity)] at h3
    unfold Measure.real
    calc _ ≤ ((Finset.Icc tau T).card : ℝ) * delta0 T := h3
      _ ≤ T * delta0 T := by
        apply mul_le_mul_of_nonneg_right _ hδ0; exact_mod_cast hcard
  -- the null set of negative rate seeds
  set N0 : Set (EpochSeed T) :=
    ⋃ J : Dyad T, (Function.eval (Sum.inr (Sum.inr (Sum.inr J)) : SeedKey T)) ⁻¹' Set.Iio 0
  have hN0 : epochLaw T N0 = 0 := by
    apply measure_iUnion_null
    intro J
    unfold epochLaw
    apply Measure.pi_eval_preimage_null
    rw [uniform01, Measure.restrict_apply measurableSet_Iio]
    have : Set.Iio (0 : ℝ) ∩ Set.Ioo 0 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo, Set.mem_empty_iff_false,
        iff_false, not_and]; intro h1 h2; linarith
    rw [this, measure_empty]
  have hae : ∀ᵐ xi ∂(epochLaw T), xi ∉ N0 := measure_eq_zero_iff_ae_notMem.1 hN0
  set η := eta K T j with hηdef
  set G : EpochSeed T → ℝ := fun xi =>
    (K : ℝ) * T * η / 2 + 4 * Gamma K T j tau xi + Bad.indicator (fun _ => (T : ℝ)) xi with hGdef
  have hGint' : Integrable G (epochLaw T) :=
    ((integrable_const _).add (hGint.const_mul 4)).add
      ((integrable_const (T : ℝ)).indicator hBadm)
  obtain ⟨-, -, -, h9, -, hηpos, hmono, -, hKT1, -⟩ := constants_facts hK hT
  have hηp : 0 < η := hηpos j
  have hKTη0 : 0 ≤ (K : ℝ) * T * η := by positivity
  -- pointwise bound off the null set
  have hpt : ∀ xi, xi ∉ N0 → negativeCredit ell j tau xi ≤ G xi := by
    intro xi hxi
    have hrs : ∀ J : Dyad T, 0 ≤ rateSeed xi J := by
      intro J
      by_contra hneg
      apply hxi
      simp only [N0, Set.mem_iUnion, Set.mem_preimage, Function.eval, Set.mem_Iio]
      exact ⟨J, lt_of_not_ge hneg⟩
    have hrate : ∀ J, 0 ≤ intervalRate K T j xi J := by
      intro J
      unfold intervalRate
      have : 0 ≤ alpha T := by unfold alpha; positivity
      exact div_nonneg (mul_nonneg this hηp.le) (hrs J)
    have hΓ : 0 ≤ Gamma K T j tau xi := by
      unfold Gamma
      apply Finset.sum_nonneg
      intro J _
      apply mul_nonneg (by positivity)
      apply le_min (mul_nonneg (by positivity) (hrate J))
      unfold alpha; positivity
    have hL0 : (0 : ℝ) < L T := by
      have : (9 : ℝ) ≤ (L T : ℝ) := by exact_mod_cast h9
      linarith
    have hW : ∀ n, 0 ≤ W ell u0 j tau xi n := by
      intro n
      unfold W
      apply mul_nonneg (by unfold alpha; positivity)
      apply Finset.sum_nonneg
      intro J _
      split_ifs with h
      · by_contra hA
        push Not at hA
        have : intervalRate K T j xi J * advantage ell u0 j tau xi J n ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hrate J) hA.le
        linarith
      · exact le_rfl
    by_cases hb : xi ∈ Bad
    · have hGx : G xi = (K : ℝ) * T * η / 2 + 4 * Gamma K T j tau xi + T := by
        simp only [hGdef, Set.indicator_of_mem hb]
      rw [hGx]
      have := L45_negCredit_le ell j tau xi T (by positivity)
        (fun n hn => L45_credit_bound hK hT ell hell j tau hj htau xi n hn)
      linarith
    · have hGx : G xi = (K : ℝ) * T * η / 2 + 4 * Gamma K T j tau xi := by
        simp only [hGdef, Set.indicator_of_notMem hb, add_zero]
      rw [hGx]
      apply L45_negCredit_le ell j tau xi _ (by positivity)
      intro n hn
      have hnot : xi ∉ Ev n := fun h => hb (Set.mem_biUnion hn h)
      simp only [hEvdef, Set.mem_setOf_eq, gt_iff_lt, not_lt] at hnot
      have := hW n
      linarith
  have hmono' : ∫ xi, negativeCredit ell j tau xi ∂epochLaw T ≤ ∫ xi, G xi ∂epochLaw T :=
    integral_mono_ae hNCint hGint' (by filter_upwards [hae] with xi hxi using hpt xi hxi)
  have hGcalc : ∫ xi, G xi ∂epochLaw T = (K : ℝ) * T * η / 2 +
      4 * (∫ xi, Gamma K T j tau xi ∂epochLaw T) + (epochLaw T).real Bad * T := by
    simp only [hGdef]
    have i0 : Integrable (fun xi : EpochSeed T => (K : ℝ) * T * η / 2) (epochLaw T) :=
      integrable_const _
    have i4 : Integrable (fun xi => 4 * Gamma K T j tau xi) (epochLaw T) := hGint.const_mul 4
    have i1 : Integrable (fun xi => (K : ℝ) * T * η / 2 + 4 * Gamma K T j tau xi) (epochLaw T) :=
      i0.add i4
    have i2 : Integrable (fun xi => Bad.indicator (fun _ => (T : ℝ)) xi) (epochLaw T) :=
      (integrable_const (T : ℝ)).indicator hBadm
    rw [integral_add i1 i2, integral_add i0 i4, integral_const, integral_const_mul,
      integral_indicator_const _ hBadm]
    simp
  have hTT : (T : ℝ) * (T * delta0 T) ≤ 1 := by
    have hT0 : (0 : ℝ) < T := by linarith
    have : (T : ℝ) * (T * delta0 T) = 1 / T := by
      unfold delta0
      rw [zpow_neg, zpow_ofNat]
      field_simp
    rw [this, div_le_one hT0]; linarith
  have hKTη : (4 : ℝ) ≤ (K : ℝ) * T * η := by
    have h1 : (K : ℝ) * T * eta K T 1 ≤ (K : ℝ) * T * η :=
      mul_le_mul_of_nonneg_left (hmono j hj1) (by positivity)
    have h2 : (1 : ℝ) ≤ Real.sqrt ((K : ℝ) * T) := by
      rw [Real.one_le_sqrt]
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK
      nlinarith
    have h3 : (9 : ℝ) ≤ (L T : ℝ) := by exact_mod_cast h9
    nlinarith
  have hB2 : (epochLaw T).real Bad * T ≤ 1 := by
    have : (epochLaw T).real Bad * T ≤ T * delta0 T * T :=
      mul_le_mul_of_nonneg_right hBadle (by positivity)
    nlinarith
  rw [hGcalc] at hmono'
  linarith
