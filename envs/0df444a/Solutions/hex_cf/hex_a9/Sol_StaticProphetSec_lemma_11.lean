-- Prove2me | solution 1 for StaticProphetSec.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T18:30:46.815485+00:00
-- url     : https://prove2.me/submissions/74497f1a-f290-4847-a0a5-1436688e0d3c

import Mathlib
import Definitions.hex_a5.hex_bd.Def_StaticProphetSec_performance
import Definitions.hex_03.hex_69.Def_StaticProphetSec_expUtil
import Definitions.hex_1b.hex_d3.Def_StaticProphetSec_expAR
import Definitions.hex_ed.hex_81.Def_StaticProphetSec_U
import Theorems.hex_40.hex_4e.Thm_StaticProphetSec_acceptance_probability

open MeasureTheory StaticProphetSec
open scoped ENNReal

private lemma mul_min_div_eq_UT (k d : ℕ) (hk : 1 ≤ k) :
    (d : ℝ≥0∞) * ENNReal.ofReal (min 1 ((k : ℝ) / (d : ℝ))) =
      (k : ℝ≥0∞) * ENNReal.ofReal (UT k d) := by
  unfold UT
  by_cases hd : d = 0
  · subst hd
    simp
  · have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_natCast k,
      ← ENNReal.ofReal_mul hdpos.le, ← ENNReal.ofReal_mul hkpos.le,
      mul_min_of_nonneg _ _ hdpos.le, mul_min_of_nonneg _ _ hkpos.le,
      mul_one, mul_one, mul_div_cancel₀ _ hdpos.ne', mul_div_cancel₀ _ hkpos.ne', min_comm]

private lemma AR_anti (k : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    AR k d₂ ≤ AR k d₁ := by
  unfold AR
  refine min_le_min_left 1 ?_
  have h1 : (0 : ℝ) < (d₁ : ℝ) + 1 := by positivity
  have h12 : (d₁ : ℝ) + 1 ≤ (d₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) h1 h12

private lemma measurableSet_eligibleSet_eq {n : ℕ} (t : ℝ) (B : Fin n → Bool) (A : Finset (Fin n)) :
    MeasurableSet {V : Fin n → ℝ | eligibleSet t V B = A} := by
  have hEq : {V : Fin n → ℝ | eligibleSet t V B = A} =
      ⋂ i : Fin n, if i ∈ A then {V : Fin n → ℝ | t < V i ∨ (V i = t ∧ B i = true)}
        else {V : Fin n → ℝ | t < V i ∨ (V i = t ∧ B i = true)}ᶜ := by
    ext V
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, eligibleSet, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h i
      by_cases hi : i ∈ A
      · simp [hi, (h i).mpr hi]
      · simp only [hi, ↓reduceIte, Set.mem_compl_iff, Set.mem_ofPred_eq]
        exact fun hc => hi ((h i).mp hc)
    · intro h i
      specialize h i
      by_cases hi : i ∈ A
      · simp only [hi, ↓reduceIte, Set.mem_ofPred_eq] at h
        exact ⟨fun _ => hi, fun _ => h⟩
      · simp only [hi, ↓reduceIte, Set.mem_compl_iff, Set.mem_ofPred_eq] at h
        exact ⟨fun hc => (h hc).elim, fun hc => (hi hc).elim⟩
  rw [hEq]
  refine MeasurableSet.iInter fun i => ?_
  have hcond : MeasurableSet {V : Fin n → ℝ | t < V i ∨ (V i = t ∧ B i = true)} := by
    have h1 : MeasurableSet {V : Fin n → ℝ | t < V i} :=
      measurableSet_Ioi.preimage (measurable_pi_apply i)
    have h2 : MeasurableSet {V : Fin n → ℝ | V i = t ∧ B i = true} := by
      by_cases hb : B i = true
      · simp only [hb, and_true]
        exact (measurableSet_singleton t).preimage (measurable_pi_apply i)
      · simp [hb]
    exact h1.union h2
  split_ifs
  · exact hcond
  · exact hcond.compl

private lemma measurable_comp_eligibleSet {n : ℕ} (t : ℝ) (B : Fin n → Bool)
    (g : Finset (Fin n) → ℝ≥0∞) :
    Measurable (fun V : Fin n → ℝ => g (eligibleSet t V B)) := by
  have hEq : (fun V : Fin n → ℝ => g (eligibleSet t V B)) =
      fun V => ∑ A : Finset (Fin n), Set.indicator {V | eligibleSet t V B = A} (fun _ => g A) V := by
    ext V
    simp [Set.indicator]
  rw [hEq]
  exact Finset.measurable_sum _ fun A _ =>
    measurable_const.indicator (measurableSet_eligibleSet_eq t B A)

private lemma U_eq_sum {n : ℕ} (t : ℝ) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    U t μ = ∑ i : Fin n, ∫⁻ v, ENNReal.ofReal (max (v - t) 0) ∂(μ i) := by
  unfold U
  rw [lintegral_finsetSum _ (fun i _ => by fun_prop)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmp := measurePreserving_eval μ i
  rw [← hmp.map_eq, lintegral_map (by fun_prop) (measurable_pi_apply i)]

private noncomputable def otherDemand {m : ℕ} (t : ℝ) (i : Fin (m + 1))
    (V' : Fin m → ℝ) (B : Fin (m + 1) → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin m => t < V' j ∨ (V' j = t ∧ B (i.succAbove j) = true)).card

private lemma card_erase_eligibleSet_eq_otherDemand {m : ℕ} (t : ℝ) (i : Fin (m + 1))
    (v : ℝ) (V' : Fin m → ℝ) (B : Fin (m + 1) → Bool) :
    ((eligibleSet t (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i |>.symm (v, V')) B).erase i).card =
      otherDemand t i V' B := by
  have hval : ∀ j : Fin m,
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i |>.symm (v, V')) (i.succAbove j) =
        V' j := fun j => by
    exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) => ℝ) i v V' j
  unfold otherDemand
  symm
  refine Finset.card_bij (fun j _ => i.succAbove j) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_erase, eligibleSet, Finset.mem_filter]
    refine ⟨Fin.succAbove_ne i j, Finset.mem_univ _, ?_⟩
    rw [hval j]
    exact hj.2
  · intro j₁ _ j₂ _ h
    exact Fin.succAbove_right_injective h
  · intro r hr
    rw [Finset.mem_erase, eligibleSet, Finset.mem_filter] at hr
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr.1
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [← hval j]
    exact hr.2.2

private lemma measurable_otherDemand_AR {m : ℕ} (k : ℕ) (t : ℝ) (i : Fin (m + 1))
    (B : Fin (m + 1) → Bool) :
    Measurable (fun V' : Fin m → ℝ => ENNReal.ofReal (AR k (otherDemand t i V' B))) := by
  have hEq : (fun V' : Fin m → ℝ => ENNReal.ofReal (AR k (otherDemand t i V' B))) =
      fun V' => ENNReal.ofReal (AR k (eligibleSet t V' (fun j => B (i.succAbove j))).card) := by
    ext V'
    rfl
  rw [hEq]
  exact measurable_comp_eligibleSet t (fun j => B (i.succAbove j)) (fun E => ENNReal.ofReal (AR k E.card))

theorem solution {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, μ i (Set.Iio 0) = 0)
    (t p : ℝ) (ht : 0 ≤ t) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ENNReal.ofReal t * (k : ℝ≥0∞) * expUtil k μ t p + U t μ * expAR k μ t p
      ≤ performance k μ t p := by
  cases n with
  | zero =>
    have hU : U t μ = 0 := by simp [U]
    have hUT : expUtil k μ t p = 0 := by
      unfold expUtil demand eligibleSet UT
      simp
    rw [hU, hUT]
    simp
  | succ m =>
    rw [(acceptance_probability k hk μ hμ t p ht hp0 hp1).2]
    have hpoint : ∀ (V : Fin (m + 1) → ℝ) (B : Fin (m + 1) → Bool),
        ∑ i : Fin (m + 1), ENNReal.ofReal (V i) *
            (if i ∈ eligibleSet t V B then
              ENNReal.ofReal (min 1 ((k : ℝ) / (demand t V B : ℝ))) else 0) =
          ENNReal.ofReal t * (k : ℝ≥0∞) * ENNReal.ofReal (UT k (demand t V B)) +
          ∑ i : Fin (m + 1), ENNReal.ofReal (max (V i - t) 0) *
            ENNReal.ofReal (AR k ((eligibleSet t V B).erase i).card) := by
      intro V B
      have hterm : ∀ i : Fin (m + 1),
          ENNReal.ofReal (V i) *
              (if i ∈ eligibleSet t V B then
                ENNReal.ofReal (min 1 ((k : ℝ) / (demand t V B : ℝ))) else 0) =
            (if i ∈ eligibleSet t V B then
              ENNReal.ofReal t * ENNReal.ofReal (min 1 ((k : ℝ) / (demand t V B : ℝ))) else 0) +
            ENNReal.ofReal (max (V i - t) 0) *
              ENNReal.ofReal (AR k ((eligibleSet t V B).erase i).card) := by
        intro i
        by_cases hi : i ∈ eligibleSet t V B
        · simp only [hi, ↓reduceIte]
          have hge : t ≤ V i := by
            simp only [eligibleSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rcases hi with hlt | ⟨heq, _⟩
            · exact hlt.le
            · exact heq.ge
          have hV : ENNReal.ofReal (V i) = ENNReal.ofReal t + ENNReal.ofReal (max (V i - t) 0) := by
            rw [← ENNReal.ofReal_add ht (le_max_right _ _), max_eq_left (by linarith),
              add_sub_cancel]
          have hD : (demand t V B : ℝ) = (((eligibleSet t V B).erase i).card : ℝ) + 1 := by
            unfold demand
            exact_mod_cast (Finset.card_erase_add_one hi).symm
          rw [hV, add_mul]
          congr 2
          unfold AR
          rw [hD]
        · simp only [hi, ↓reduceIte, mul_zero, zero_add]
          have hle : V i ≤ t := by
            simp only [eligibleSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            by_contra hlt
            push Not at hlt
            exact hi (Or.inl hlt)
          have hmax : max (V i - t) 0 = 0 := max_eq_right (by linarith)
          simp [hmax]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm ((eligibleSet t V B).card : ℝ≥0∞),
        mul_assoc]
      change ENNReal.ofReal t * ((demand t V B : ℝ≥0∞) *
          ENNReal.ofReal (min 1 ((k : ℝ) / (demand t V B : ℝ)))) = _
      rw [mul_min_div_eq_UT k (demand t V B) hk, ← mul_assoc]
    simp_rw [hpoint, mul_add, Finset.sum_add_distrib]
    have hmeas1 : Measurable (fun V : Fin (m + 1) → ℝ =>
        ∑ B : Fin (m + 1) → Bool,
          coinProb p B * (ENNReal.ofReal t * (k : ℝ≥0∞) * ENNReal.ofReal (UT k (demand t V B)))) :=
      Finset.measurable_sum _ fun B _ =>
        measurable_const.mul (measurable_const.mul
          (measurable_comp_eligibleSet t B (fun E => ENNReal.ofReal (UT k E.card))))
    have hmeas2 : Measurable (fun V : Fin (m + 1) → ℝ =>
        ∑ B : Fin (m + 1) → Bool,
          coinProb p B * ∑ i : Fin (m + 1), ENNReal.ofReal (max (V i - t) 0) *
            ENNReal.ofReal (AR k ((eligibleSet t V B).erase i).card)) :=
      Finset.measurable_sum _ fun B _ =>
        measurable_const.mul (Finset.measurable_sum _ fun i _ =>
          (by fun_prop : Measurable fun V : Fin (m + 1) → ℝ => ENNReal.ofReal (max (V i - t) 0)).mul
            (measurable_comp_eligibleSet t B (fun E => ENNReal.ofReal (AR k (E.erase i).card))))
    rw [lintegral_add_left hmeas1]
    have hfirst :
        ∫⁻ V, ∑ B : Fin (m + 1) → Bool,
            coinProb p B * (ENNReal.ofReal t * (k : ℝ≥0∞) * ENNReal.ofReal (UT k (demand t V B)))
            ∂Measure.pi μ =
          ENNReal.ofReal t * (k : ℝ≥0∞) * expUtil k μ t p := by
      have hre : ∀ V : Fin (m + 1) → ℝ,
          ∑ B : Fin (m + 1) → Bool,
            coinProb p B * (ENNReal.ofReal t * (k : ℝ≥0∞) * ENNReal.ofReal (UT k (demand t V B))) =
          ENNReal.ofReal t * (k : ℝ≥0∞) *
            ∑ B : Fin (m + 1) → Bool, coinProb p B * ENNReal.ofReal (UT k (demand t V B)) := by
        intro V
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        ring
      simp_rw [hre]
      have hmeasUT : Measurable (fun V : Fin (m + 1) → ℝ =>
          ∑ B : Fin (m + 1) → Bool, coinProb p B * ENNReal.ofReal (UT k (demand t V B))) :=
        Finset.measurable_sum _ fun B _ =>
          Measurable.const_mul
            (measurable_comp_eligibleSet t B (fun E => ENNReal.ofReal (UT k E.card))) _
      rw [lintegral_const_mul _ hmeasUT]
      rfl
    rw [hfirst]
    refine add_le_add_right ?_ _
    have hswap : ∀ V : Fin (m + 1) → ℝ,
        ∑ B : Fin (m + 1) → Bool,
          coinProb p B * ∑ i : Fin (m + 1), ENNReal.ofReal (max (V i - t) 0) *
            ENNReal.ofReal (AR k ((eligibleSet t V B).erase i).card) =
        ∑ i : Fin (m + 1), ENNReal.ofReal (max (V i - t) 0) *
          ∑ B : Fin (m + 1) → Bool,
            coinProb p B * ENNReal.ofReal (AR k ((eligibleSet t V B).erase i).card) := by
      intro V
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun B _ => ?_
      ring
    simp_rw [hswap]
    rw [lintegral_finsetSum (f := fun i V =>
      ENNReal.ofReal (max (V i - t) 0) *
        ∑ B : Fin (m + 1) → Bool,
          coinProb p B * ENNReal.ofReal (AR k ((eligibleSet t V B).erase i).card)) _ (fun i _ =>
      (by fun_prop : Measurable fun V : Fin (m + 1) → ℝ => ENNReal.ofReal (max (V i - t) 0)).mul
        (Finset.measurable_sum _ fun B _ =>
          measurable_const.mul (measurable_comp_eligibleSet t B (fun E =>
            ENNReal.ofReal (AR k (E.erase i).card)))))]
    rw [U_eq_sum t μ, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmp := measurePreserving_piFinSuccAbove μ i
    have hmap : ((μ i).prod (Measure.pi (fun j : Fin m => μ (i.succAbove j)))).map e.symm =
        Measure.pi μ := by
      rw [← hmp.map_eq, Measure.map_map e.symm.measurable e.measurable]
      simp [e]
    have hfact :
        ∫⁻ V, ENNReal.ofReal (max (V i - t) 0) *
            ∑ B : Fin (m + 1) → Bool,
              coinProb p B * ENNReal.ofReal (AR k ((eligibleSet t V B).erase i).card)
            ∂Measure.pi μ =
          (∫⁻ v, ENNReal.ofReal (max (v - t) 0) ∂(μ i)) *
          (∫⁻ V', ∑ B : Fin (m + 1) → Bool,
              coinProb p B * ENNReal.ofReal (AR k (otherDemand t i V' B))
              ∂Measure.pi (fun j : Fin m => μ (i.succAbove j))) := by
      rw [← hmap, lintegral_map (by
        exact (by fun_prop : Measurable fun V : Fin (m + 1) → ℝ => ENNReal.ofReal (max (V i - t) 0)).mul
          (Finset.measurable_sum _ fun B _ =>
            measurable_const.mul (measurable_comp_eligibleSet t B (fun E =>
              ENNReal.ofReal (AR k (E.erase i).card))))) e.symm.measurable]
      have harg : ∀ q : ℝ × (Fin m → ℝ),
          ENNReal.ofReal (max ((e.symm q) i - t) 0) *
              ∑ B : Fin (m + 1) → Bool,
                coinProb p B * ENNReal.ofReal (AR k ((eligibleSet t (e.symm q) B).erase i).card) =
            ENNReal.ofReal (max (q.1 - t) 0) *
              ∑ B : Fin (m + 1) → Bool,
                coinProb p B * ENNReal.ofReal (AR k (otherDemand t i q.2 B)) := by
        rintro ⟨v, V'⟩
        congr 1
        · simp [e]
        · refine Finset.sum_congr rfl fun B _ => ?_
          rw [card_erase_eligibleSet_eq_otherDemand t i v V' B]
      simp_rw [harg]
      have hm1 : Measurable (fun v : ℝ => ENNReal.ofReal (max (v - t) 0)) := by fun_prop
      have hm2 : Measurable (fun V' : Fin m → ℝ =>
          ∑ B : Fin (m + 1) → Bool,
            coinProb p B * ENNReal.ofReal (AR k (otherDemand t i V' B))) :=
        Finset.measurable_sum _ fun B _ =>
          measurable_const.mul (measurable_otherDemand_AR k t i B)
      exact lintegral_prod_mul (f := fun v : ℝ => ENNReal.ofReal (max (v - t) 0))
        (g := fun V' : Fin m → ℝ => ∑ B : Fin (m + 1) → Bool,
          coinProb p B * ENNReal.ofReal (AR k (otherDemand t i V' B)))
        hm1.aemeasurable hm2.aemeasurable
    rw [hfact]
    gcongr
    have hother_eq :
        ∫⁻ V', ∑ B : Fin (m + 1) → Bool,
            coinProb p B * ENNReal.ofReal (AR k (otherDemand t i V' B))
            ∂Measure.pi (fun j : Fin m => μ (i.succAbove j)) =
          ∫⁻ V, ∑ B : Fin (m + 1) → Bool,
            coinProb p B * ENNReal.ofReal (AR k ((eligibleSet t V B).erase i).card)
            ∂Measure.pi μ := by
      have hmeasAR : Measurable (fun V : Fin (m + 1) → ℝ =>
          ∑ B : Fin (m + 1) → Bool,
            coinProb p B * ENNReal.ofReal (AR k ((eligibleSet t V B).erase i).card)) :=
        Finset.measurable_sum _ fun B _ =>
          Measurable.const_mul (measurable_comp_eligibleSet t B (fun E =>
            ENNReal.ofReal (AR k (E.erase i).card))) _
      rw [← hmap, lintegral_map hmeasAR e.symm.measurable]
      have harg2 : ∀ q : ℝ × (Fin m → ℝ),
          ∑ B : Fin (m + 1) → Bool,
            coinProb p B * ENNReal.ofReal (AR k ((eligibleSet t (e.symm q) B).erase i).card) =
          (1 : ℝ≥0∞) * ∑ B : Fin (m + 1) → Bool,
            coinProb p B * ENNReal.ofReal (AR k (otherDemand t i q.2 B)) := by
        rintro ⟨v, V'⟩
        rw [one_mul]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [card_erase_eligibleSet_eq_otherDemand t i v V' B]
      simp_rw [harg2]
      have hm2 : Measurable (fun V' : Fin m → ℝ =>
          ∑ B : Fin (m + 1) → Bool,
            coinProb p B * ENNReal.ofReal (AR k (otherDemand t i V' B))) :=
        Finset.measurable_sum _ fun B _ =>
          measurable_const.mul (measurable_otherDemand_AR k t i B)
      rw [lintegral_prod_mul (f := fun _ : ℝ => (1 : ℝ≥0∞))
        (g := fun V' : Fin m → ℝ => ∑ B : Fin (m + 1) → Bool,
          coinProb p B * ENNReal.ofReal (AR k (otherDemand t i V' B)))
        aemeasurable_const hm2.aemeasurable]
      simp
    rw [hother_eq]
    unfold expAR
    refine lintegral_mono fun V => Finset.sum_le_sum fun B _ => ?_
    gcongr
    exact AR_anti k (Finset.card_erase_le)
