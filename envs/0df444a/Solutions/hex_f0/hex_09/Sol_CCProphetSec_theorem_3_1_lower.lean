-- Prove2me | solution 1 for CCProphetSec.theorem_3_1_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:45:08.191275+00:00
-- url     : https://prove2.me/submissions/9e779e77-9fa5-4615-a2d8-4e96880f4087

import Mathlib
import Definitions.hex_63.hex_08.Def_CCProphetSec_Achieves
import Definitions.hex_f6.hex_c2.Def_CCProphetSec_IsGeneral
import Definitions.hex_0b.hex_55.Def_CCProphetSec_IsActivation
import Definitions.hex_9c.hex_29.Def_CCProphetSec_IsTimeThreshold
import Definitions.hex_1d.hex_77.Def_CCProphetSec_IsSingleThreshold


open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CCProphetSec

instance unif01_isProb : IsProbabilityMeasure unif01 := by
  unfold unif01; constructor; simp

lemma unif01_Iic (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : unif01 (Set.Iic θ) = ENNReal.ofReal θ := by
  unfold unif01
  rw [Measure.restrict_apply measurableSet_Iic]
  rw [show Set.Iic θ ∩ Set.Icc 0 1 = Set.Icc 0 θ by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]; constructor <;> intro h <;>
      refine ⟨?_, ?_⟩ <;> try linarith [h.1, h.2]
    · exact ⟨h.1, h.2.trans h1⟩]
  simp

lemma unif01_Ioi (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : unif01 (Set.Ioi θ) = ENNReal.ofReal (1 - θ) := by
  rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), unif01_Iic θ h0 h1,
    measure_univ, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h0]

/-- law of one coordinate `(t, V, U)` -/
noncomputable def coordLaw (G : Measure ℝ≥0) : Measure (ℝ × ℝ≥0 × ℝ) := unif01.prod (G.prod unif01)

instance coordLaw_isProb (G : Measure ℝ≥0) [IsProbabilityMeasure G] :
    IsProbabilityMeasure (coordLaw G) := by
  unfold coordLaw; infer_instance

lemma inputLaw_eq (n k : ℕ) (F : Fin n → Measure ℝ≥0) :
    inputLaw n k F = Measure.pi fun e : Fin n × Fin k => coordLaw (F e.1) := rfl

lemma inputLaw_isProb (n k : ℕ) (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i)) :
    IsProbabilityMeasure (inputLaw n k F) := by
  rw [inputLaw_eq]; infer_instance

lemma inputLaw_box (n k : ℕ) (F : Fin n → Measure ℝ≥0) (hF : ∀ i, IsProbabilityMeasure (F i))
    (S : Fin n × Fin k → Set (ℝ × ℝ≥0 × ℝ)) :
    inputLaw n k F (Set.univ.pi S) = ∏ e, coordLaw (F e.1) (S e) := by
  rw [inputLaw_eq]; exact Measure.pi_pi _ _

/-- reward is zero when every accepted reward has value zero -/
lemma reward_eq_zero {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ)
    (h : ∀ e, D e x = true → (x e).2.1 = 0) : reward D x = 0 := by
  classical
  unfold reward
  apply le_antisymm _ zero_le
  apply Finset.sup_le
  intro e he
  simp only [Finset.mem_filter] at he
  exact (h e he.2.1).le

lemma reward_le {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) (c : ℝ≥0)
    (h : ∀ e, (x e).2.1 ≤ c) : reward D x ≤ c := by
  classical
  unfold reward
  exact Finset.sup_le fun e _ => h e

lemma stopTime_le {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) (e : Fin n × Fin k)
    (he : D e x = true) : stopTime D x ≤ (x e).1 := by
  classical
  unfold stopTime
  have hne : (Finset.univ.filter fun e => D e x = true).Nonempty := ⟨e, by simp [he]⟩
  rw [dif_pos hne]
  exact Finset.inf'_le _ (by simp [he])

lemma le_stopTime {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) (e : Fin n × Fin k)
    (he : D e x = true) : ∃ e', D e' x = true ∧ (x e').1 = stopTime D x := by
  classical
  unfold stopTime
  have hne : (Finset.univ.filter fun e => D e x = true).Nonempty := ⟨e, by simp [he]⟩
  rw [dif_pos hne]
  obtain ⟨e', he', h⟩ := Finset.exists_mem_eq_inf' hne fun e => (x e).1
  exact ⟨e', by simpa using he', h.symm⟩

/-- if some reward is accepted and all accepted rewards at the stopping time have value `v`,
the reward is `v` -/
lemma reward_eq_of {n k : ℕ} (D : Rule n k) (x : Fin n × Fin k → ℝ × ℝ≥0 × ℝ) (v : ℝ≥0)
    (e0 : Fin n × Fin k) (he0 : D e0 x = true)
    (h : ∀ e, D e x = true → (x e).1 = stopTime D x → (x e).2.1 = v) : reward D x = v := by
  classical
  obtain ⟨e', he', ht⟩ := le_stopTime D x e0 he0
  unfold reward
  apply le_antisymm
  · apply Finset.sup_le
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact (h e he.1 he.2).le
  · rw [← h e' he' ht]
    exact Finset.le_sup (f := fun e => (x e).2.1) (by simp [he', ht])

end CCProphetSec



open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CCProphetSec

/-- the two-type instance: type 0 is deterministically `1`, type 1 is `0` w.p. `p`, `a` w.p. `1-p` -/
noncomputable def inst2 (p : ℝ) (a : ℝ≥0) : Fin 2 → Measure ℝ≥0 := fun i =>
  if i = 0 then Measure.dirac 1
  else ENNReal.ofReal p • Measure.dirac 0 + ENNReal.ofReal (1 - p) • Measure.dirac a

lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

lemma inst2_zero (p : ℝ) (a : ℝ≥0) : inst2 p a 0 = Measure.dirac 1 := by simp [inst2]
lemma inst2_one (p : ℝ) (a : ℝ≥0) :
    inst2 p a 1 = ENNReal.ofReal p • Measure.dirac 0 + ENNReal.ofReal (1 - p) • Measure.dirac a := by
  simp [inst2]

open Classical in
lemma inst2_one_apply (p : ℝ) (a : ℝ≥0) (s : Set ℝ≥0) :
    inst2 p a 1 s = ENNReal.ofReal p * (if (0:ℝ≥0) ∈ s then 1 else 0)
      + ENNReal.ofReal (1 - p) * (if a ∈ s then 1 else 0) := by
  classical
  rw [inst2_one]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply, Measure.dirac_apply]
  simp [Set.indicator_apply]

lemma inst2_isProb (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : ℝ≥0) :
    ∀ i, IsProbabilityMeasure (inst2 p a i) := by
  intro i
  rcases fin2_cases i with rfl | rfl
  · rw [inst2_zero]; infer_instance
  · constructor
    rw [inst2_one_apply]
    simp only [Set.mem_univ, if_true, mul_one]
    rw [← ENNReal.ofReal_add hp0 (by linarith)]
    simp

lemma coordLaw_val (G : Measure ℝ≥0) [IsProbabilityMeasure G] (T : Set ℝ) (A : Set ℝ≥0) :
    coordLaw G {y | y.1 ∈ T ∧ y.2.1 ∈ A} = unif01 T * G A := by
  rw [show {y : ℝ × ℝ≥0 × ℝ | y.1 ∈ T ∧ y.2.1 ∈ A} = T ×ˢ (A ×ˢ Set.univ) by
    ext y; simp]
  unfold coordLaw
  rw [Measure.prod_prod, Measure.prod_prod]
  simp

lemma coordLaw_val' (G : Measure ℝ≥0) [IsProbabilityMeasure G] (A : Set ℝ≥0) :
    coordLaw G {y | y.2.1 ∈ A} = G A := by
  have := coordLaw_val G Set.univ A
  simp only [Set.mem_univ, true_and, measure_univ, one_mul] at this
  exact this

lemma measurableSet_val (A : Set ℝ≥0) (hA : MeasurableSet A) :
    MeasurableSet {y : ℝ × ℝ≥0 × ℝ | y.2.1 ∈ A} :=
  measurable_snd.fst hA

lemma measurableSet_dtrue (d : ℝ × ℝ≥0 × ℝ → Bool) (hd : Measurable d) :
    MeasurableSet {y | d y = true} := hd (measurableSet_singleton true)

/-- the bound `E[ALG] ≤ a(1 - P0 - P1) + P1` for local rules on `inst2`, in `ℝ≥0∞` form -/
theorem local_value_le_aux (p θ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (a : ℝ≥0) (ha : 1 ≤ a) (k : ℕ) (d : Fin 2 × Fin k → ℝ × ℝ≥0 × ℝ → Bool)
    (hd : ∀ e, Measurable (d e)) :
    let μ := inputLaw 2 k (inst2 p a)
    let S0 : Fin 2 × Fin k → Set (ℝ × ℝ≥0 × ℝ) := fun e =>
      if e.1 = 0 then {y | y.2.1 = 1 ∧ d e y = false} else {y | y.2.1 = 0}
    let SB : Fin 2 × Fin k → Set (ℝ × ℝ≥0 × ℝ) := fun e =>
      if e.1 = 0 then {y | y.2.1 = 1} else {y | θ < y.1 ∧ (y.2.1 = 0 ∨ y.2.1 = a)}
    let SN : Fin 2 × Fin k → Set (ℝ × ℝ≥0 × ℝ) := fun e =>
      if e.1 = 0 then {y | y.2.1 = 1 ∧ ¬ (y.1 ≤ θ ∧ d e y = true)}
      else {y | θ < y.1 ∧ (y.2.1 = 0 ∨ y.2.1 = a)}
    value 2 k (inst2 p a) (fun e x => d e (x e)) ≤
      (a : ℝ≥0∞) * μ (Set.univ.pi S0 ∪ (Set.univ.pi SB \ Set.univ.pi SN))ᶜ
        + μ (Set.univ.pi SB \ Set.univ.pi SN) := by
  intro μ S0 SB SN
  classical
  have hF := inst2_isProb p hp0 hp1 a
  haveI : IsProbabilityMeasure μ := inputLaw_isProb 2 k _ hF
  set D : Rule 2 k := fun e x => d e (x e) with hDdef
  set SG : Fin 2 × Fin k → Set (ℝ × ℝ≥0 × ℝ) := fun e =>
      if e.1 = 0 then {y | y.2.1 = 1} else {y | y.2.1 = 0 ∨ y.2.1 = a} with hSG
  set B0 := Set.univ.pi S0
  set B1 := Set.univ.pi SB \ Set.univ.pi SN
  have hmS0 : ∀ e, MeasurableSet (S0 e) := by
    intro e; by_cases h : e.1 = 0
    · simp only [S0, h, if_true]
      exact (measurableSet_val {1} (measurableSet_singleton _)).inter
        (hd e (measurableSet_singleton false))
    · simp only [S0, h, if_false]; exact measurableSet_val {0} (measurableSet_singleton _)
  have hmSB : ∀ e, MeasurableSet (SB e) := by
    intro e; by_cases h : e.1 = 0
    · simp only [SB, h, if_true]; exact measurableSet_val {1} (measurableSet_singleton _)
    · simp only [SB, h, if_false]
      exact (measurable_fst measurableSet_Ioi).inter
        ((measurableSet_val {0} (measurableSet_singleton _)).union
          (measurableSet_val {a} (measurableSet_singleton _)))
  have hmSN : ∀ e, MeasurableSet (SN e) := by
    intro e; by_cases h : e.1 = 0
    · simp only [SN, h, if_true]
      refine (measurableSet_val {1} (measurableSet_singleton _)).inter (MeasurableSet.compl ?_)
      exact (measurable_fst measurableSet_Iic).inter (hd e (measurableSet_singleton true))
    · simp only [SN, h, if_false]
      exact (measurable_fst measurableSet_Ioi).inter
        ((measurableSet_val {0} (measurableSet_singleton _)).union
          (measurableSet_val {a} (measurableSet_singleton _)))
  have hmB0 : MeasurableSet B0 := MeasurableSet.univ_pi hmS0
  have hmB1 : MeasurableSet B1 :=
    (MeasurableSet.univ_pi hmSB).diff (MeasurableSet.univ_pi hmSN)
  -- G has full measure
  have hG : μ (Set.univ.pi SG)ᶜ = 0 := by
    have hm : ∀ e, MeasurableSet (SG e) := by
      intro e; by_cases h : e.1 = 0
      · simp only [SG, h, if_true]; exact measurableSet_val {1} (measurableSet_singleton _)
      · simp only [SG, h, if_false]
        exact (measurableSet_val {0} (measurableSet_singleton _)).union
          (measurableSet_val {a} (measurableSet_singleton _))
    rw [measure_compl (MeasurableSet.univ_pi hm) (measure_ne_top _ _), measure_univ]
    have : μ (Set.univ.pi SG) = 1 := by
      show inputLaw 2 k (inst2 p a) _ = 1
      rw [inputLaw_box 2 k _ hF]
      apply Finset.prod_eq_one
      intro e _
      haveI := hF e.1
      rcases fin2_cases e.1 with h | h
      · simp only [SG, h, if_true]
        rw [show {y : ℝ × ℝ≥0 × ℝ | y.2.1 = 1} = {y | y.2.1 ∈ ({1} : Set ℝ≥0)} by rfl,
          coordLaw_val', inst2_zero]
        simp
      · have h' : e.1 ≠ 0 := by rw [h]; decide
        simp only [SG, h', if_false]
        rw [show {y : ℝ × ℝ≥0 × ℝ | y.2.1 = 0 ∨ y.2.1 = a} =
          {y | y.2.1 ∈ ({0, a} : Set ℝ≥0)} by ext; simp, coordLaw_val', h, inst2_one_apply]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, if_true, mul_one, or_true]
        rw [← ENNReal.ofReal_add hp0 (by linarith)]; simp
    rw [this]; simp
  -- pointwise bound
  have hpt : ∀ x ∈ Set.univ.pi SG, (reward D x : ℝ≥0∞) ≤
      (B0 ∪ B1)ᶜ.indicator (fun _ => (a : ℝ≥0∞)) x + B1.indicator 1 x := by
    intro x hx
    rw [Set.mem_univ_pi] at hx
    by_cases h0 : x ∈ B0
    · have : reward D x = 0 := by
        apply reward_eq_zero
        intro e he
        have := (Set.mem_univ_pi.mp h0) e
        by_cases h : e.1 = 0
        · simp only [S0, h, if_true, Set.mem_setOf_eq] at this
          exact absurd he (by simp [D, this.2])
        · simp only [S0, h, if_false, Set.mem_setOf_eq] at this; exact this
      rw [this]; simp
    by_cases h1 : x ∈ B1
    · have hnot : x ∉ (B0 ∪ B1)ᶜ := by simp [h1]
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem h1, zero_add, Pi.one_apply]
      have hB := h1
      obtain ⟨hSB, hSN⟩ := hB
      rw [Set.mem_univ_pi] at hSB
      simp only [Set.mem_univ_pi, not_forall] at hSN
      obtain ⟨e, he⟩ := hSN
      have he0 : e.1 = 0 := by
        by_contra h
        exact he (by have := hSB e; simp only [SB, h, if_false] at this; simp only [SN, h,
          if_false]; exact this)
      have hSBe := hSB e
      simp only [SB, he0, if_true, Set.mem_setOf_eq] at hSBe
      have hacc : (x e).1 ≤ θ ∧ d e (x e) = true := by
        by_contra hc
        apply he
        simp only [SN, he0, if_true, Set.mem_setOf_eq]
        exact ⟨hSBe, hc⟩
      have hr : reward D x = 1 := by
        apply reward_eq_of D x 1 e hacc.2
        intro e' he' ht
        have hle := stopTime_le D x e hacc.2
        have hSBe' := hSB e'
        by_cases h' : e'.1 = 0
        · simp only [SB, h', if_true, Set.mem_setOf_eq] at hSBe'; exact hSBe'
        · simp only [SB, h', if_false, Set.mem_setOf_eq] at hSBe'
          exfalso; linarith [hSBe'.1, hacc.1]
      rw [hr]; simp
    · have hmem : x ∈ (B0 ∪ B1)ᶜ := by simp [h0, h1]
      rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem h1, add_zero]
      have : reward D x ≤ a := by
        apply reward_le
        intro e
        have := hx e
        by_cases h : e.1 = 0
        · simp only [SG, h, if_true, Set.mem_setOf_eq] at this; rw [this]; exact ha
        · simp only [SG, h, if_false, Set.mem_setOf_eq] at this
          rcases this with h' | h' <;> rw [h'] ; exact zero_le
      exact_mod_cast this
  have hae : ∀ᵐ x ∂μ, (reward D x : ℝ≥0∞) ≤
      (B0 ∪ B1)ᶜ.indicator (fun _ => (a : ℝ≥0∞)) x + B1.indicator 1 x := by
    rw [ae_iff]
    refine measure_mono_null ?_ hG
    intro x hx
    by_contra hx'
    exact hx (hpt x (by simpa using hx'))
  calc value 2 k (inst2 p a) D = ∫⁻ x, (reward D x : ℝ≥0∞) ∂μ := rfl
    _ ≤ ∫⁻ x, ((B0 ∪ B1)ᶜ.indicator (fun _ => (a : ℝ≥0∞)) x + B1.indicator 1 x) ∂μ :=
        lintegral_mono_ae hae
    _ = (a : ℝ≥0∞) * μ (B0 ∪ B1)ᶜ + μ B1 := by
        rw [lintegral_add_left (measurable_const.indicator (hmB0.union hmB1).compl),
          lintegral_indicator_const (hmB0.union hmB1).compl,
          lintegral_indicator_one hmB1]

end CCProphetSec

namespace CCProphetSec

lemma coord_dirac_one_inter (S : Set (ℝ × ℝ≥0 × ℝ)) :
    coordLaw (Measure.dirac 1) ({y | y.2.1 = 1} ∩ S) = coordLaw (Measure.dirac 1) S := by
  rw [Set.inter_comm]
  apply measure_inter_conull
  have h1 : coordLaw (Measure.dirac (1:ℝ≥0)) {y | y.2.1 ∈ ({1} : Set ℝ≥0)} = 1 := by
    rw [coordLaw_val']; simp
  simp only [Set.mem_singleton_iff] at h1
  have hm : MeasurableSet {y : ℝ × ℝ≥0 × ℝ | y.2.1 = 1} :=
    measurableSet_val {1} (measurableSet_singleton _)
  rw [measure_compl hm (measure_ne_top _ _), h1]
  simp

lemma ofReal_prod_one_sub {k : ℕ} (μ : Measure (ℝ × ℝ≥0 × ℝ)) [IsProbabilityMeasure μ]
    (S : Fin k → Set (ℝ × ℝ≥0 × ℝ)) (hS : ∀ j, MeasurableSet (S j)) :
    ∏ j, μ (S j)ᶜ = ENNReal.ofReal (∏ j, (1 - μ.real (S j))) := by
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => by
    have := measureReal_le_one (μ := μ) (s := S j); linarith)]
  apply Finset.prod_congr rfl
  intro j _
  rw [prob_compl_eq_one_sub (hS j), ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one,
    ofReal_measureReal]

theorem local_value_le (p θ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (a : ℝ≥0) (ha : 1 ≤ a) (k : ℕ) (d : Fin 2 × Fin k → ℝ × ℝ≥0 × ℝ → Bool)
    (hd : ∀ e, Measurable (d e)) :
    value 2 k (inst2 p a) (fun e x => d e (x e)) ≤
      ENNReal.ofReal ((a : ℝ) * (1 - p ^ k * ∏ j : Fin k,
          (1 - (coordLaw (Measure.dirac 1)).real {y | d (0, j) y = true})
        - (1 - θ) ^ k * (1 - ∏ j : Fin k,
          (1 - (coordLaw (Measure.dirac 1)).real {y | y.1 ≤ θ ∧ d (0, j) y = true})))
        + (1 - θ) ^ k * (1 - ∏ j : Fin k,
          (1 - (coordLaw (Measure.dirac 1)).real {y | y.1 ≤ θ ∧ d (0, j) y = true}))) := by
  classical
  have hF := inst2_isProb p hp0 hp1 a
  have key := local_value_le_aux p θ hp0 hp1 hθ0 hθ1 a ha k d hd
  simp only at key
  set μ := inputLaw 2 k (inst2 p a)
  haveI : IsProbabilityMeasure μ := inputLaw_isProb 2 k _ hF
  set α : Fin k → ℝ := fun j => (coordLaw (Measure.dirac 1)).real {y | d (0, j) y = true}
  set β : Fin k → ℝ := fun j =>
    (coordLaw (Measure.dirac 1)).real {y | y.1 ≤ θ ∧ d (0, j) y = true}
  set S0 : Fin 2 × Fin k → Set (ℝ × ℝ≥0 × ℝ) := fun e =>
      if e.1 = 0 then {y | y.2.1 = 1 ∧ d e y = false} else {y | y.2.1 = 0}
  set SB : Fin 2 × Fin k → Set (ℝ × ℝ≥0 × ℝ) := fun e =>
      if e.1 = 0 then {y | y.2.1 = 1} else {y | θ < y.1 ∧ (y.2.1 = 0 ∨ y.2.1 = a)}
  set SN : Fin 2 × Fin k → Set (ℝ × ℝ≥0 × ℝ) := fun e =>
      if e.1 = 0 then {y | y.2.1 = 1 ∧ ¬ (y.1 ≤ θ ∧ d e y = true)}
      else {y | θ < y.1 ∧ (y.2.1 = 0 ∨ y.2.1 = a)}
  have ha0 : a ≠ 0 := by intro h; rw [h] at ha; exact absurd ha (by norm_num)
  have hmd : ∀ e, MeasurableSet {y : ℝ × ℝ≥0 × ℝ | d e y = true} :=
    fun e => hd e (measurableSet_singleton true)
  have hmdθ : ∀ e, MeasurableSet {y : ℝ × ℝ≥0 × ℝ | y.1 ≤ θ ∧ d e y = true} :=
    fun e => (measurable_fst measurableSet_Iic).inter (hmd e)
  -- type-1 coordinate facts
  have hT1a : coordLaw (inst2 p a 1) {y | y.2.1 = 0} = ENNReal.ofReal p := by
    haveI := hF 1
    rw [show {y : ℝ × ℝ≥0 × ℝ | y.2.1 = 0} = {y | y.2.1 ∈ ({0} : Set ℝ≥0)} by rfl,
      coordLaw_val', inst2_one_apply]
    simp only [Set.mem_singleton_iff, if_true, mul_one, ha0, if_false, mul_zero, add_zero]
  have hT1b : coordLaw (inst2 p a 1) {y | θ < y.1 ∧ (y.2.1 = 0 ∨ y.2.1 = a)} =
      ENNReal.ofReal (1 - θ) := by
    haveI := hF 1
    rw [show {y : ℝ × ℝ≥0 × ℝ | θ < y.1 ∧ (y.2.1 = 0 ∨ y.2.1 = a)} =
      {y | y.1 ∈ Set.Ioi θ ∧ y.2.1 ∈ ({0, a} : Set ℝ≥0)} by ext; simp,
      coordLaw_val, inst2_one_apply, unif01_Ioi θ hθ0 hθ1]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, if_true, mul_one, or_true]
    rw [← ENNReal.ofReal_add hp0 (by linarith)]; simp
  have hprod : ∀ (S : Fin 2 × Fin k → Set (ℝ × ℝ≥0 × ℝ)), μ (Set.univ.pi S) =
      (∏ j, coordLaw (Measure.dirac 1) (S (0, j))) * ∏ j, coordLaw (inst2 p a 1) (S (1, j)) := by
    intro S
    show inputLaw 2 k (inst2 p a) _ = _
    rw [inputLaw_box 2 k _ hF, Fintype.prod_prod_type, Fin.prod_univ_two]
    simp only [inst2_zero]
  -- measure of B0
  have hB0 : μ (Set.univ.pi S0) = ENNReal.ofReal (p ^ k * ∏ j, (1 - α j)) := by
    rw [hprod]
    simp only [S0, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
    rw [hT1a]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_mul (pow_nonneg hp0 _), ENNReal.ofReal_pow hp0, mul_comm]
    congr 1
    rw [← ofReal_prod_one_sub _ (fun j => {y | d (0, j) y = true}) (fun j => hmd _)]
    apply Finset.prod_congr rfl; intro j _
    rw [show {y : ℝ × ℝ≥0 × ℝ | y.2.1 = 1 ∧ d (0, j) y = false} =
      {y | y.2.1 = 1} ∩ {y | d (0, j) y = true}ᶜ by ext; simp, coord_dirac_one_inter]
  have hSB : μ (Set.univ.pi SB) = ENNReal.ofReal ((1 - θ) ^ k) := by
    rw [hprod]
    simp only [SB, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
    rw [hT1b]
    have : coordLaw (Measure.dirac (1:ℝ≥0)) {y | y.2.1 = 1} = 1 := by
      rw [show {y : ℝ × ℝ≥0 × ℝ | y.2.1 = 1} = {y | y.2.1 ∈ ({1} : Set ℝ≥0)} by rfl,
        coordLaw_val']; simp
    simp [this, ENNReal.ofReal_pow (by linarith : 0 ≤ 1 - θ)]
  have hSN : μ (Set.univ.pi SN) = ENNReal.ofReal ((1 - θ) ^ k * ∏ j, (1 - β j)) := by
    rw [hprod]
    simp only [SN, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
    rw [hT1b]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_mul (pow_nonneg (by linarith) _), ENNReal.ofReal_pow (by linarith), mul_comm]
    congr 1
    rw [← ofReal_prod_one_sub _ (fun j => {y | y.1 ≤ θ ∧ d (0, j) y = true}) (fun j => hmdθ _)]
    apply Finset.prod_congr rfl; intro j _
    rw [show {y : ℝ × ℝ≥0 × ℝ | y.2.1 = 1 ∧ ¬ (y.1 ≤ θ ∧ d (0, j) y = true)} =
      {y | y.2.1 = 1} ∩ {y | y.1 ≤ θ ∧ d (0, j) y = true}ᶜ by ext; simp, coord_dirac_one_inter]
  have hsub : Set.univ.pi SN ⊆ Set.univ.pi SB := by
    intro x hx
    rw [Set.mem_univ_pi] at hx ⊢
    intro e; have := hx e
    by_cases h : e.1 = 0
    · simp only [SN, SB, h, if_true, Set.mem_setOf_eq] at this ⊢; exact this.1
    · simp only [SN, SB, h, if_false] at this ⊢; exact this
  have hmSN : MeasurableSet (Set.univ.pi SN) := by
    apply MeasurableSet.univ_pi; intro e; by_cases h : e.1 = 0
    · simp only [SN, h, if_true]
      exact (measurableSet_val {1} (measurableSet_singleton _)).inter (hmdθ e).compl
    · simp only [SN, h, if_false]
      exact (measurable_fst measurableSet_Ioi).inter
        ((measurableSet_val {0} (measurableSet_singleton _)).union
          (measurableSet_val {a} (measurableSet_singleton _)))
  have hβ1 : ∀ j, 0 ≤ 1 - β j := fun j => by
    have := measureReal_le_one (μ := coordLaw (Measure.dirac (1:ℝ≥0)))
      (s := {y | y.1 ≤ θ ∧ d (0, j) y = true}); simp only [β]; linarith
  have hβ1' : ∀ j, 1 - β j ≤ 1 := fun j => by
    have := measureReal_nonneg (μ := coordLaw (Measure.dirac (1:ℝ≥0)))
      (s := {y | y.1 ≤ θ ∧ d (0, j) y = true})
    simp only [β]; linarith
  have hQ0 : 0 ≤ ∏ j, (1 - β j) := Finset.prod_nonneg fun j _ => hβ1 j
  have hQ1 : ∏ j, (1 - β j) ≤ 1 := Finset.prod_le_one (fun j _ => hβ1 j) (fun j _ => hβ1' j)
  have hθk : 0 ≤ (1 - θ) ^ k := pow_nonneg (by linarith) _
  have hB1 : μ (Set.univ.pi SB \ Set.univ.pi SN) =
      ENNReal.ofReal ((1 - θ) ^ k * (1 - ∏ j, (1 - β j))) := by
    rw [measure_diff hsub hmSN.nullMeasurableSet (measure_ne_top _ _), hSB, hSN,
      ← ENNReal.ofReal_sub _ (mul_nonneg hθk hQ0)]
    congr 1; ring
  -- disjointness and the final computation
  have hdisj : Disjoint (Set.univ.pi S0) (Set.univ.pi SB \ Set.univ.pi SN) := by
    rw [Set.disjoint_left]
    intro x h0 h1
    obtain ⟨hSBx, hSNx⟩ := h1
    apply hSNx
    rw [Set.mem_univ_pi] at h0 hSBx ⊢
    intro e
    by_cases h : e.1 = 0
    · have := h0 e
      simp only [S0, SN, h, if_true, Set.mem_setOf_eq] at this ⊢
      exact ⟨this.1, fun hc => by rw [this.2] at hc; exact absurd hc.2 (by simp)⟩
    · have := hSBx e
      simp only [SB, SN, h, if_false] at this ⊢; exact this
  have hmB1 : MeasurableSet (Set.univ.pi SB \ Set.univ.pi SN) := by
    refine MeasurableSet.diff ?_ hmSN
    apply MeasurableSet.univ_pi; intro e; by_cases h : e.1 = 0
    · simp only [SB, h, if_true]; exact measurableSet_val {1} (measurableSet_singleton _)
    · simp only [SB, h, if_false]
      exact (measurable_fst measurableSet_Ioi).inter
        ((measurableSet_val {0} (measurableSet_singleton _)).union
          (measurableSet_val {a} (measurableSet_singleton _)))
  have hU : μ (Set.univ.pi S0 ∪ (Set.univ.pi SB \ Set.univ.pi SN)) =
      ENNReal.ofReal (p ^ k * ∏ j, (1 - α j)) + ENNReal.ofReal ((1 - θ) ^ k * (1 - ∏ j, (1 - β j))) := by
    rw [measure_union hdisj hmB1, hB0, hB1]
  set P0 := p ^ k * ∏ j, (1 - α j)
  set P1 := (1 - θ) ^ k * (1 - ∏ j, (1 - β j))
  have hP0 : 0 ≤ P0 := mul_nonneg (pow_nonneg hp0 _) (Finset.prod_nonneg fun j _ => by
    have := measureReal_le_one (μ := coordLaw (Measure.dirac (1:ℝ≥0)))
      (s := {y | d (0, j) y = true}); simp only [α]; linarith)
  have hP1 : 0 ≤ P1 := mul_nonneg hθk (by linarith)
  have hsum : P0 + P1 ≤ 1 := by
    have := prob_le_one (μ := μ) (s := Set.univ.pi S0 ∪ (Set.univ.pi SB \ Set.univ.pi SN))
    rw [hU, ← ENNReal.ofReal_add hP0 hP1] at this
    exact (ENNReal.ofReal_le_one).mp this
  have hc : μ (Set.univ.pi S0 ∪ (Set.univ.pi SB \ Set.univ.pi SN))ᶜ = ENNReal.ofReal (1 - P0 - P1) := by
    rw [prob_compl_eq_one_sub ((MeasurableSet.univ_pi fun e => ?_).union hmB1), hU,
      ← ENNReal.ofReal_add hP0 hP1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
    · congr 1; ring
    · by_cases h : e.1 = 0
      · simp only [S0, h, if_true]
        exact (measurableSet_val {1} (measurableSet_singleton _)).inter
          (hd e (measurableSet_singleton false))
      · simp only [S0, h, if_false]; exact measurableSet_val {0} (measurableSet_singleton _)
  refine key.trans (le_of_eq ?_)
  rw [hc, hB1, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (by positivity) (by linarith)) hP1]

end CCProphetSec



open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CCProphetSec

lemma sup_fin2 (v : Fin 2 → ℝ≥0) : Finset.univ.sup v = max (v 0) (v 1) := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} from rfl]
  simp [Finset.sup_insert]

theorem expectedOpt_inst2 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : ℝ≥0) (ha : 1 ≤ a) :
    expectedOpt (inst2 p a) = ENNReal.ofReal (p + (1 - p) * a) := by
  have hF := inst2_isProb p hp0 hp1 a
  unfold expectedOpt
  have h0 : ∀ᵐ v ∂(Measure.pi (inst2 p a)), v 0 = 1 := by
    have hmp := measurePreserving_eval (inst2 p a) 0
    rw [ae_iff]
    have : {v : Fin 2 → ℝ≥0 | ¬ v 0 = 1} = (fun v => v 0) ⁻¹' {1}ᶜ := by ext; simp
    rw [this, hmp.measure_preimage (measurableSet_singleton _).compl.nullMeasurableSet, inst2_zero]
    simp
  have hcongr : ∀ᵐ v ∂(Measure.pi (inst2 p a)),
      ((Finset.univ.sup v : ℝ≥0) : ℝ≥0∞) = ((max 1 (v 1) : ℝ≥0) : ℝ≥0∞) := by
    filter_upwards [h0] with v hv
    rw [sup_fin2, hv]
  rw [lintegral_congr_ae hcongr]
  have hmp := measurePreserving_eval (inst2 p a) 1
  have := hmp.lintegral_comp (f := fun w : ℝ≥0 => ((max 1 w : ℝ≥0) : ℝ≥0∞)) (by fun_prop)
  simp only [Function.eval] at this
  rw [this, inst2_one, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  simp only [smul_eq_mul, zero_le, max_eq_left_of_lt, le_refl]
  rw [max_eq_left zero_le, max_eq_right ha,
    ENNReal.ofReal_add hp0 (mul_nonneg (sub_nonneg.mpr hp1) (NNReal.coe_nonneg a)),
    ENNReal.ofReal_mul (sub_nonneg.mpr hp1)]
  simp

end CCProphetSec



open Real

namespace CCProphetSec

lemma eps_L_ge (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ exp (-8)) : 8 ≤ log (1 / ε) := by
  rw [one_div, log_inv, le_neg]
  calc log ε ≤ log (exp (-8)) := log_le_log hε0 hε
    _ = -8 := log_exp _

lemma eps_eq_exp (ε : ℝ) (hε0 : 0 < ε) : ε = exp (-log (1 / ε)) := by
  rw [one_div, log_inv, neg_neg, exp_log hε0]

lemma sqrt_eps_eq (ε : ℝ) (hε0 : 0 < ε) : √ε = exp (-log (1 / ε) / 2) := by
  rw [exp_half, ← eps_eq_exp ε hε0]

lemma exp_neg_half_lt_inv (L : ℝ) (hL : 0 < L) : exp (-L / 2) < 1 / L := by
  have h := quadratic_le_exp_of_nonneg (x := L / 2) (by linarith)
  rw [neg_div, exp_neg, one_div]
  apply inv_strictAnti₀ hL
  nlinarith

lemma two_le_log_L (L : ℝ) (hL : 8 ≤ L) : 2 ≤ log L := by
  rw [le_log_iff_exp_le (by linarith)]
  have : exp 2 < 7.39 := by
    have := Real.exp_one_lt_d9
    rw [show (2:ℝ) = 1 + 1 by norm_num, exp_add]; nlinarith [exp_pos 1]
  linarith

end CCProphetSec



open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace CCProphetSec

noncomputable def aOf (ε : ℝ) : ℝ≥0 := 1 + Real.toNNReal (√ε)

lemma aOf_coe (ε : ℝ) : (aOf ε : ℝ) = 1 + √ε := by
  simp [aOf, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]

lemma one_le_aOf (ε : ℝ) : 1 ≤ aOf ε := by simp [aOf]

lemma measurable_decide_of {α : Type*} [MeasurableSpace α] (P : α → Prop) [DecidablePred P]
    (h : MeasurableSet {a | P a}) : Measurable fun a => decide (P a) := by
  apply measurable_to_countable'
  intro b
  cases b
  · convert h.compl using 1; ext; simp
  · convert h using 1; ext; simp

lemma not_achieves_of_local (C : AlgClass) (ε : ℝ) (k : ℕ) (p : ℝ) (a : ℝ≥0) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1)
    (hC : ∀ D, C 2 k (inst2 p a) D → ∃ d : Fin 2 × Fin k → ℝ × ℝ≥0 × ℝ → Bool,
      (∀ e, Measurable (d e)) ∧ D = fun e x => d e (x e))
    (hlt : ∀ d : Fin 2 × Fin k → ℝ × ℝ≥0 × ℝ → Bool, (∀ e, Measurable (d e)) →
      value 2 k (inst2 p a) (fun e x => d e (x e)) < ENNReal.ofReal (1 - ε) * expectedOpt (inst2 p a)) :
    ¬ Achieves C ε k := by
  intro h
  obtain ⟨D, hD, hv⟩ := h 2 (inst2 p a) (inst2_isProb p hp0 hp1 a)
  obtain ⟨d, hd, rfl⟩ := hC D hD
  exact absurd hv (not_le.mpr (hlt d hd))

/-- product of numbers in `[0,1]` is at most each factor -/
lemma prod_le_factor {k : ℕ} (f : Fin k → ℝ) (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, f j ≤ 1) (j : Fin k) :
    ∏ i, f i ≤ f j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact mul_le_of_le_one_right (h0 j) (Finset.prod_le_one (fun i _ => h0 i) (fun i _ => h1 i))

lemma coord_dirac_Ioi (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (coordLaw (Measure.dirac (1:ℝ≥0))).real {y | θ < y.1} = 1 - θ := by
  have := coordLaw_val (Measure.dirac (1:ℝ≥0)) (Set.Ioi θ) Set.univ
  simp only [Set.mem_Ioi, Set.mem_univ, and_true, measure_univ, mul_one] at this
  rw [measureReal_def, this, unif01_Ioi θ h0 h1, ENNReal.toReal_ofReal (by linarith)]

lemma A_le_B (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (d : ℝ × ℝ≥0 × ℝ → Bool) (hd : Measurable d) :
    (coordLaw (Measure.dirac (1:ℝ≥0))).real {y | d y = true} ≤
      (1 - θ) + (coordLaw (Measure.dirac (1:ℝ≥0))).real {y | y.1 ≤ θ ∧ d y = true} := by
  rw [← coord_dirac_Ioi θ h0 h1]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro y hy
  by_cases h : θ < y.1
  · exact Or.inl h
  · exact Or.inr ⟨not_lt.mp h, hy⟩

lemma final_ineq (δ p ε P0 P1 : ℝ) (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hε : 0 ≤ ε)
    (h : p * δ + ε * (1 + δ) < (1 + δ) * P0 + δ * P1) :
    (1 + δ) * (1 - P0 - P1) + P1 < (1 - ε) * (p + (1 - p) * (1 + δ)) := by
  nlinarith [mul_nonneg (mul_nonneg hε hp) hδ]

lemma caseA_arith (L lL k δ p ε : ℝ) (hL : 8 ≤ L) (hlogL : 2 ≤ lL) (hk : 1 ≤ k)
    (hk32 : 32 * k * lL < L) (hp : p = 1 / L) (hδ0 : 0 < δ) (hδL : δ < 1 / L) (hεδ : ε = δ ^ 2) :
    p * δ + ε * (1 + δ) < δ * (1 / (8 * k)) := by
  have hL0 : 0 < L := by linarith
  have h1 : 8 / L < 1 / (8 * k) := by
    rw [div_lt_div_iff₀ hL0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hlogL (by linarith : (0:ℝ) ≤ k)]
  have hδ1 : δ ≤ 1 := by
    have : 1 / L ≤ 1 := by rw [div_le_one hL0]; linarith
    linarith
  have h2 : p + δ * (1 + δ) < 8 / L := by
    have e1 : δ * (1 + δ) ≤ 2 * δ := by nlinarith
    have e2 : p + 2 * δ < 3 / L := by
      rw [hp]; have : 3 / L = 1 / L + 2 * (1 / L) := by ring
      linarith
    have e3 : 3 / L < 8 / L := div_lt_div_of_pos_right (by norm_num) hL0
    linarith
  have : δ * (p + δ * (1 + δ)) < δ * (1 / (8 * k)) := mul_lt_mul_of_pos_left (by linarith) hδ0
  rw [hεδ]; nlinarith

lemma caseB_arith (L : ℝ) (k : ℕ) (δ p ε : ℝ) (hL : 8 ≤ L) (hk : 1 ≤ k)
    (hk32 : 32 * k * Real.log L < L) (hlogL : 2 ≤ Real.log L) (hp : p = 1 / L) (hδ0 : 0 < δ)
    (hδe : δ = exp (-L / 2)) (hδ8 : δ < 1 / 8) (hεδ : ε = δ ^ 2) :
    p * δ + ε * (1 + δ) < p ^ k * (1 / (4 * k)) ^ k := by
  have hL0 : 0 < L := by linarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h4k : 4 * (k : ℝ) ≤ L := by nlinarith
  have hpow : p ^ k * (1 / (4 * k)) ^ k = 1 / (4 * k * L) ^ k := by
    rw [hp, ← mul_pow, ← one_div_pow]
    congr 1
    field_simp
  have hbig : (4 * (k:ℝ) * L) ^ k < exp (L / 16) := by
    calc (4 * (k:ℝ) * L) ^ k ≤ (L ^ 2) ^ k := by
          apply pow_le_pow_left₀ (by positivity); nlinarith
      _ = exp (k * (2 * Real.log L)) := by
          rw [← Real.log_rpow hL0 2, Real.exp_nat_mul, Real.exp_log (by positivity)]
          norm_cast
      _ < exp (L / 16) := by apply exp_lt_exp.mpr; nlinarith
  have hsmall : 2 * δ ≤ exp (-(L / 16)) := by
    rw [hδe]
    have : exp (-L / 2) * exp (7 * L / 16) = exp (-(L / 16)) := by rw [← exp_add]; ring_nf
    have h7 : 2 ≤ exp (7 * L / 16) := by linarith [add_one_le_exp (7 * L / 16)]
    nlinarith [exp_pos (-L / 2)]
  have hP0 : exp (-(L / 16)) < p ^ k * (1 / (4 * k)) ^ k := by
    rw [hpow, exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) hbig
  have hp8 : p ≤ 1 / 8 := by rw [hp]; exact one_div_le_one_div_of_le (by norm_num) hL
  have : p * δ + ε * (1 + δ) < 2 * δ := by
    rw [hεδ]; nlinarith
  linarith

/-- The arithmetic core of the lower bound for time-dependent local rules (App. C). -/
theorem local_time_lt (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ exp (-8)) (k : ℕ) (hk : 0 < k)
    (hkc : (k : ℝ) < 1 / 32 * (log (1 / ε) / log (log (1 / ε))))
    (d : Fin 2 × Fin k → ℝ × ℝ≥0 × ℝ → Bool) (hd : ∀ e, Measurable (d e)) :
    value 2 k (inst2 (1 / log (1 / ε)) (aOf ε)) (fun e x => d e (x e)) <
      ENNReal.ofReal (1 - ε) * expectedOpt (inst2 (1 / log (1 / ε)) (aOf ε)) := by
  have hL : 8 ≤ log (1 / ε) := eps_L_ge ε hε0 hε
  have hlogL : 2 ≤ log (log (1 / ε)) := two_le_log_L _ hL
  have hp0 : 0 ≤ 1 / log (1 / ε) := by positivity
  have hp1 : 1 / log (1 / ε) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hL
  have hδe : √ε = exp (-log (1 / ε) / 2) := sqrt_eps_eq ε hε0
  have hδL : √ε < 1 / log (1 / ε) := by rw [hδe]; exact exp_neg_half_lt_inv _ (by linarith)
  have hδ0 : 0 < √ε := Real.sqrt_pos.mpr hε0
  have hεδ : ε = √ε ^ 2 := (Real.sq_sqrt hε0.le).symm
  have hδ8 : √ε < 1 / 8 := hδL.trans_le (one_div_le_one_div_of_le (by norm_num) hL)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk32 : 32 * k * log (log (1 / ε)) < log (1 / ε) := by
    have h1 : (k:ℝ) * log (log (1 / ε)) < log (1 / ε) / 32 := by
      calc (k:ℝ) * log (log (1 / ε)) < 1 / 32 * (log (1 / ε) / log (log (1 / ε))) *
            log (log (1 / ε)) := mul_lt_mul_of_pos_right hkc (by linarith)
        _ = log (1 / ε) / 32 := by field_simp
    linarith
  have hε1 : ε < 1 := by nlinarith
  have ha : (aOf ε : ℝ) = 1 + √ε := aOf_coe ε
  generalize log (1 / ε) = L at *
  generalize hpdef : 1 / L = p at *
  generalize √ε = δ at *
  set θ : ℝ := 1 / (2 * k) with hθdef
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθdef, div_le_one (by positivity)]; linarith
  have hb := local_value_le p θ hp0 (by linarith) hθ0 hθ1 (aOf ε) (one_le_aOf ε) k d hd
  rw [expectedOpt_inst2 p hp0 (by linarith) (aOf ε) (one_le_aOf ε),
    ← ENNReal.ofReal_mul (by linarith)]
  refine lt_of_le_of_lt hb ?_
  have hpos : 0 < (1 - ε) * (p + (1 - p) * (1 + δ)) := by
    have : 0 < (1 - p) * (1 + δ) := mul_pos (by linarith) (by linarith)
    exact mul_pos (by linarith) (by linarith)
  rw [ha, ENNReal.ofReal_lt_ofReal_iff hpos]
  set A : Fin k → ℝ := fun j => (coordLaw (Measure.dirac 1)).real {y | d (0, j) y = true}
  set B : Fin k → ℝ := fun j =>
    (coordLaw (Measure.dirac 1)).real {y | y.1 ≤ θ ∧ d (0, j) y = true}
  have hA1 : ∀ j, A j ≤ 1 := fun j => measureReal_le_one
  have hB0 : ∀ j, 0 ≤ B j := fun j => measureReal_nonneg
  have hB1 : ∀ j, B j ≤ 1 := fun j => measureReal_le_one
  have hAB : ∀ j, A j ≤ (1 - θ) + B j := fun j => A_le_B θ hθ0 hθ1 _ (hd (0, j))
  have hQ0 : 0 ≤ ∏ j, (1 - B j) := Finset.prod_nonneg fun j _ => by linarith [hB1 j]
  have hQ1 : ∏ j, (1 - B j) ≤ 1 :=
    Finset.prod_le_one (fun j _ => by linarith [hB1 j]) (fun j _ => by linarith [hB0 j])
  have hR0 : 0 ≤ ∏ j, (1 - A j) := Finset.prod_nonneg fun j _ => by linarith [hA1 j]
  have hθk : 1 / 2 ≤ (1 - θ) ^ k := by
    have := one_add_mul_le_pow (a := -θ) (by linarith) k
    rw [← sub_eq_add_neg] at this
    have h2 : (k : ℝ) * θ = 1 / 2 := by rw [hθdef]; field_simp
    linarith
  have hP0 : 0 ≤ p ^ k * ∏ j, (1 - A j) := mul_nonneg (pow_nonneg hp0 _) hR0
  have hP1 : 0 ≤ (1 - θ) ^ k * (1 - ∏ j, (1 - B j)) :=
    mul_nonneg (by linarith) (by linarith)
  apply final_ineq δ p ε _ _ hδ0.le hp0 hε0.le
  by_cases hcase : 1 / (4 * k) ≤ 1 - ∏ j, (1 - B j)
  · have hX : 1 / (8 * k) ≤ (1 - θ) ^ k * (1 - ∏ j, (1 - B j)) := by
      calc 1 / (8 * (k:ℝ)) = 1 / 2 * (1 / (4 * k)) := by field_simp; ring
        _ ≤ _ := mul_le_mul hθk hcase (by positivity) (by linarith)
    have := caseA_arith L (log L) k δ p ε hL hlogL hkR hk32 hpdef.symm hδ0 (by rw [hpdef]; exact hδL) hεδ
    have h2 : δ * (1 / (8 * k)) ≤ δ * ((1 - θ) ^ k * (1 - ∏ j, (1 - B j))) :=
      mul_le_mul_of_nonneg_left hX hδ0.le
    nlinarith
  · push_neg at hcase
    have hBj : ∀ j, B j < 1 / (4 * k) := by
      intro j
      have := prod_le_factor (fun j => 1 - B j) (fun j => by linarith [hB1 j])
        (fun j => by linarith [hB0 j]) j
      linarith
    have hAj : ∀ j, 1 / (4 * k) ≤ 1 - A j := by
      intro j
      have h1 := hAB j; have h2 := hBj j
      have : θ = 2 * (1 / (4 * (k:ℝ))) := by rw [hθdef]; field_simp; ring
      linarith
    have hRk : (1 / (4 * (k:ℝ))) ^ k ≤ ∏ j, (1 - A j) := by
      calc (1 / (4 * (k:ℝ))) ^ k = ∏ _j : Fin k, (1 / (4 * (k:ℝ))) := by simp
        _ ≤ _ := Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => hAj j)
    have := caseB_arith L k δ p ε hL hk hk32 hlogL hpdef.symm hδ0 hδe hδ8 hεδ
    have h2 : p ^ k * (1 / (4 * k)) ^ k ≤ p ^ k * ∏ j, (1 - A j) :=
      mul_le_mul_of_nonneg_left hRk (pow_nonneg hp0 _)
    nlinarith

end CCProphetSec



open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace CCProphetSec

lemma activation_local (n k : ℕ) (F : Fin n → Measure ℝ≥0) (D : Rule n k)
    (hD : IsActivation n k F D) : ∃ d : Fin n × Fin k → ℝ × ℝ≥0 × ℝ → Bool,
      (∀ e, Measurable (d e)) ∧ D = fun e x => d e (x e) := by
  obtain ⟨g, hg, -, rfl⟩ := hD
  refine ⟨fun e y => decide (y.2.2 < g e y.2.1 y.1), fun e => ?_, rfl⟩
  apply measurable_decide_of
  exact measurableSet_lt measurable_snd.snd
    ((hg e).comp (measurable_snd.fst.prodMk measurable_fst))

lemma timeRule_local (n k : ℕ) (τ : ℝ → ℝ≥0) (u : ℝ → ℝ) (hτ : Measurable τ) (hu : Measurable u) :
    ∃ d : Fin n × Fin k → ℝ × ℝ≥0 × ℝ → Bool,
      (∀ e, Measurable (d e)) ∧ (timeRule τ u : Rule n k) = fun e x => d e (x e) := by
  classical
  refine ⟨fun e y => decide (τ y.1 < y.2.1 ∨ (y.2.1 = τ y.1 ∧ u y.1 < y.2.2)), fun e => ?_, ?_⟩
  · apply measurable_decide_of
    exact (measurableSet_lt (hτ.comp measurable_fst) measurable_snd.fst).union
      ((measurableSet_eq_fun measurable_snd.fst (hτ.comp measurable_fst)).inter
        (measurableSet_lt (hu.comp measurable_fst) measurable_snd.snd))
  · funext e x
    unfold timeRule
    congr 1

lemma timeThreshold_local (n k : ℕ) (F : Fin n → Measure ℝ≥0) (D : Rule n k)
    (hD : IsTimeThreshold n k F D) : ∃ d : Fin n × Fin k → ℝ × ℝ≥0 × ℝ → Bool,
      (∀ e, Measurable (d e)) ∧ D = fun e x => d e (x e) := by
  obtain ⟨τ, u, hτ, hu, rfl⟩ := hD
  exact timeRule_local n k τ u hτ hu

/-- Lower bound for activation-based algorithms (Theorem C.1, lower bound). -/
theorem lb_activation : ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∀ k : ℕ, 0 < k →
    (k : ℝ) < c * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) →
      ¬ Achieves IsActivation ε k := by
  refine ⟨1 / 32, exp (-8), by norm_num, exp_pos _, fun ε hε k hk hkc => ?_⟩
  have hL := eps_L_ge ε hε.1 hε.2
  exact not_achieves_of_local IsActivation ε k _ (aOf ε) (by positivity)
    (by rw [div_le_one (by linarith)]; linarith)
    (fun D hD => activation_local 2 k _ D hD)
    (fun d hd => local_time_lt ε hε.1 hε.2 k hk hkc d hd)

/-- Lemma 4.2: lower bound for time-based threshold algorithms. -/
theorem lb_timeThreshold : ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∀ k : ℕ, 0 < k →
    (k : ℝ) < c * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) →
      ¬ Achieves IsTimeThreshold ε k := by
  refine ⟨1 / 32, exp (-8), by norm_num, exp_pos _, fun ε hε k hk hkc => ?_⟩
  have hL := eps_L_ge ε hε.1 hε.2
  exact not_achieves_of_local IsTimeThreshold ε k _ (aOf ε) (by positivity)
    (by rw [div_le_one (by linarith)]; linarith)
    (fun D hD => timeThreshold_local 2 k _ D hD)
    (fun d hd => local_time_lt ε hε.1 hε.2 k hk hkc d hd)

end CCProphetSec



open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace CCProphetSec

lemma coord_dirac_time_indep (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (S : Set (ℝ≥0 × ℝ))
    (hS : MeasurableSet S) :
    (coordLaw (Measure.dirac (1:ℝ≥0))).real {y | y.1 ≤ θ ∧ y.2 ∈ S} =
      θ * (coordLaw (Measure.dirac (1:ℝ≥0))).real {y | y.2 ∈ S} := by
  have e1 : {y : ℝ × ℝ≥0 × ℝ | y.1 ≤ θ ∧ y.2 ∈ S} = Set.Iic θ ×ˢ S := by ext; simp
  have e2 : {y : ℝ × ℝ≥0 × ℝ | y.2 ∈ S} = Set.univ ×ˢ S := by ext; simp
  rw [e1, e2, measureReal_def, measureReal_def]
  unfold coordLaw
  rw [Measure.prod_prod, Measure.prod_prod, unif01_Iic θ h0 h1, measure_univ, one_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal h0]

lemma one_sub_pow_bound (r θ : ℝ) (k : ℕ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hk : 0 < k)
    (hθ : θ = 1 / (2 * k)) : r / 3 ≤ 1 - (1 - θ * r) ^ k := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hθ0 : 0 ≤ θ * r := by rw [hθ]; positivity
  have hθ1 : θ * r ≤ 1 := by
    rw [hθ]; rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h1 : (1 - θ * r) ^ k ≤ exp (-(k * (θ * r))) := by
    calc (1 - θ * r) ^ k ≤ (exp (-(θ * r))) ^ k := by
          apply pow_le_pow_left₀ (by linarith)
          linarith [add_one_le_exp (-(θ * r))]
      _ = exp (-(k * (θ * r))) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : (k:ℝ) * (θ * r) = r / 2 := by rw [hθ]; field_simp
  rw [h2] at h1
  have h3 : exp (-(r / 2)) ≤ 1 / (1 + r / 2) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp (r / 2)])
  have h4 : 1 / (1 + r / 2) ≤ 1 - r / 3 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

lemma single_arith (L : ℝ) (k : ℕ) (δ ε r : ℝ) (hL : 8 ≤ L) (hk : 1 ≤ k)
    (hkc : (k:ℝ) < 1 / 16 * L) (hδ0 : 0 < δ) (hδe : δ = exp (-L / 2)) (hδ8 : δ < 1 / 40)
    (hεδ : ε = δ ^ 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (P0 P1 : ℝ) (hP0 : (1 / 32) ^ k * (1 - r) ^ k ≤ P0)
    (hP1 : r / 6 ≤ P1) (hP0' : 0 ≤ P0) (hP1' : 0 ≤ P1) :
    1 / 32 * δ + ε * (1 + δ) < (1 + δ) * P0 + δ * P1 := by
  by_cases hr : 1 / 2 ≤ r
  · have : δ * (1 / 12) ≤ δ * P1 := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
    have : 0 ≤ (1 + δ) * P0 := mul_nonneg (by linarith) hP0'
    rw [hεδ]; nlinarith
  · push_neg at hr
    have hpow : (1 / 64 : ℝ) ^ k ≤ P0 := by
      refine le_trans ?_ hP0
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by norm_num); nlinarith
    have hbig : (64:ℝ) ^ k < exp (L / 2) := by
      have hl : Real.log 64 < 4.2 := by
        rw [show (64:ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
        have := Real.log_two_lt_d9; push_cast; linarith
      calc (64:ℝ) ^ k = exp (k * Real.log 64) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        _ < exp (L / 2) := by
            apply exp_lt_exp.mpr
            have : (0:ℝ) ≤ Real.log 64 := Real.log_nonneg (by norm_num)
            nlinarith
    have hP0δ : δ < (1 / 64 : ℝ) ^ k := by
      rw [hδe, one_div_pow, neg_div, exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by positivity) hbig
    have : 0 ≤ δ * P1 := mul_nonneg hδ0.le hP1'
    have : P0 ≤ (1 + δ) * P0 := by nlinarith
    rw [hεδ]; nlinarith

/-- lower bound for single-threshold algorithms (`Θ(ln 1/ε)`, lower half) -/
theorem lb_singleThreshold : ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∀ k : ℕ,
    0 < k → (k : ℝ) < c * Real.log (1 / ε) → ¬ Achieves IsSingleThreshold ε k := by
  refine ⟨1 / 16, exp (-8), by norm_num, exp_pos _, fun ε hε k hk hkc => ?_⟩
  obtain ⟨hε0, hε⟩ := hε
  have hL : 8 ≤ log (1 / ε) := eps_L_ge ε hε0 hε
  have hδe : √ε = exp (-log (1 / ε) / 2) := sqrt_eps_eq ε hε0
  have hδ0 : 0 < √ε := Real.sqrt_pos.mpr hε0
  have hεδ : ε = √ε ^ 2 := (Real.sq_sqrt hε0.le).symm
  have hδ40 : √ε < 1 / 40 := by
    rw [hδe]
    have : exp (-log (1 / ε) / 2) ≤ exp (-4) := exp_le_exp.mpr (by linarith)
    have h4 : exp (-4) < 1 / 40 := by
      rw [exp_neg, ← one_div]
      apply one_div_lt_one_div_of_lt (by norm_num)
      have he : (2.7:ℝ) < exp 1 := by have := Real.exp_one_gt_d9; linarith
      calc (40:ℝ) < 2.7 ^ 4 := by norm_num
        _ < exp 1 ^ 4 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        _ = exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hε1 : ε < 1 := by nlinarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : (aOf ε : ℝ) = 1 + √ε := aOf_coe ε
  intro hach
  obtain ⟨D, hD, hv⟩ := hach 2 (inst2 (1 / 32) (aOf ε)) (inst2_isProb _ (by norm_num) (by norm_num) _)
  obtain ⟨τ, u, rfl⟩ := hD
  classical
  set d' : ℝ≥0 × ℝ → Bool := fun z => decide (τ < z.1 ∨ (z.1 = τ ∧ u < z.2)) with hd'
  have hmd' : Measurable d' := by
    apply measurable_decide_of
    exact (measurableSet_lt measurable_const measurable_fst).union
      ((measurableSet_eq_fun measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const measurable_snd))
  have hDeq : (timeRule (fun _ => τ) (fun _ => u) : Rule 2 k) = fun e x => d' (x e).2 := by
    funext e x; unfold timeRule; congr 1
  rw [hDeq] at hv
  have hmS : MeasurableSet {z : ℝ≥0 × ℝ | d' z = true} := hmd' (measurableSet_singleton true)
  set θ : ℝ := 1 / (2 * k) with hθdef
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθdef, div_le_one (by positivity)]; linarith
  have hb := local_value_le (1 / 32) θ (by norm_num) (by norm_num) hθ0 hθ1 (aOf ε) (one_le_aOf ε) k
    (fun _ y => d' y.2) (fun _ => hmd'.comp measurable_snd)
  set r := (coordLaw (Measure.dirac (1:ℝ≥0))).real {y | y.2 ∈ {z | d' z = true}} with hrdef
  have hα : (coordLaw (Measure.dirac 1)).real {y : ℝ × ℝ≥0 × ℝ | d' y.2 = true} = r := rfl
  have hβ : (coordLaw (Measure.dirac 1)).real {y : ℝ × ℝ≥0 × ℝ | y.1 ≤ θ ∧ d' y.2 = true}
        = θ * r := coord_dirac_time_indep θ hθ0 hθ1 _ hmS
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
  rw [hα, hβ] at hb
  rw [expectedOpt_inst2 _ (by norm_num) (by norm_num) (aOf ε) (one_le_aOf ε),
    ← ENNReal.ofReal_mul (by linarith)] at hv
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr1 : r ≤ 1 := measureReal_le_one
  have hθk : 1 / 2 ≤ (1 - θ) ^ k := by
    have := one_add_mul_le_pow (a := -θ) (by linarith) k
    rw [← sub_eq_add_neg] at this
    have h2 : (k : ℝ) * θ = 1 / 2 := by rw [hθdef]; field_simp
    linarith
  have hb1 := one_sub_pow_bound r θ k hr0 hr1 hk hθdef
  have hq1 : (1 - θ * r) ^ k ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  have hP1 : r / 6 ≤ (1 - θ) ^ k * (1 - (1 - θ * r) ^ k) := by
    calc r / 6 = 1 / 2 * (r / 3) := by ring
      _ ≤ _ := mul_le_mul hθk hb1 (by positivity) (by linarith)
  have hP0' : 0 ≤ (1 / 32 : ℝ) ^ k * (1 - r) ^ k := by
    apply mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have hP1' : 0 ≤ (1 - θ) ^ k * (1 - (1 - θ * r) ^ k) := mul_nonneg (by linarith) (by linarith)
  have key := single_arith (log (1 / ε)) k (√ε) ε r hL hk (by linarith) hδ0 hδe hδ40 hεδ hr0 hr1
    _ _ le_rfl hP1 hP0' hP1'
  have hfin := final_ineq (√ε) (1 / 32) ε _ _ hδ0.le (by norm_num) hε0.le key
  rw [ha] at hb
  have hpos : 0 < (1 - ε) * (1 / 32 + (1 - 1 / 32) * (1 + √ε)) := by
    apply mul_pos (by linarith); nlinarith
  rw [ha] at hv
  have := hv.trans hb
  rw [ENNReal.ofReal_le_ofReal_iff'] at this
  rcases this with h | h
  · exact absurd h (not_le.mpr hfin)
  · linarith

end CCProphetSec


open CCProphetSec in
theorem solution :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∀ k : ℕ, 0 < k →
      (k : ℝ) < c * Real.log (1 / ε) → ¬ Achieves IsSingleThreshold ε k := lb_singleThreshold

