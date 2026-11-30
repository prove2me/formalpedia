-- Prove2me | solution 1 for RecoveryStorage3SUM.Sampler.coinLaw_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:21:51.430047+00:00
-- url     : https://prove2.me/submissions/049811ae-8b03-4338-af9a-47f3cefa0c9d

import Mathlib
import Definitions.hex_a8.hex_e2.Def_RecoveryStorage3SUM_Sampler

set_option autoImplicit false

namespace RS3_AC
open MatroidSensOracle RecoveryStorage3SUM.Sampler MeasureTheory

lemma draw_lt (u : unitInterval) {m : ℕ} (hm : 0 < m) : draw u m < m := by
  unfold draw
  exact lt_of_le_of_lt (min_le_right _ _) (by omega)

lemma draw_measurable (m : ℕ) : Measurable (fun u : unitInterval => draw u m) := by
  have h1 : Measurable (fun u : unitInterval => ⌊(u : ℝ) * m⌋₊) :=
    Nat.measurable_floor.comp (measurable_subtype_coe.mul_const _)
  have h2 : Measurable (fun n : ℕ => min n (m - 1)) := measurable_of_countable _
  exact h2.comp h1

lemma level_measurable (m k : ℕ) : MeasurableSet {u : unitInterval | draw u m = k} :=
  draw_measurable m (measurableSet_singleton k)

lemma level_volume {m k : ℕ} (hm : 0 < m) (hk : k < m) :
    volume {u : unitInterval | draw u m = k} = ENNReal.ofReal ((m : ℝ)⁻¹) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hkR : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have ha0 : (0 : ℝ) ≤ k / m := by positivity
  have ha1 : (k : ℝ) / m ≤ 1 := by rw [div_le_one hmR]; linarith
  have hb0 : (0 : ℝ) ≤ (k + 1) / m := by positivity
  have hb1 : ((k : ℝ) + 1) / m ≤ 1 := by rw [div_le_one hmR]; linarith
  set a : unitInterval := ⟨k / m, ha0, ha1⟩
  set b : unitInterval := ⟨(k + 1) / m, hb0, hb1⟩
  have hlen : ((b : ℝ) - a) = (m : ℝ)⁻¹ := by
    simp only [a, b]; field_simp; ring
  have hsub1 : Set.Ico a b ⊆ {u : unitInterval | draw u m = k} := by
    intro u hu
    obtain ⟨h1, h2⟩ := hu
    have h1' : (k : ℝ) / m ≤ u := h1
    have h2' : (u : ℝ) < (k + 1) / m := h2
    rw [div_le_iff₀ hmR] at h1'
    rw [lt_div_iff₀ hmR] at h2'
    have hf : ⌊(u : ℝ) * m⌋₊ = k := by
      rw [Nat.floor_eq_iff (mul_nonneg u.2.1 hmR.le)]
      exact ⟨h1', h2'⟩
    show min _ _ = k
    rw [hf]; omega
  have hsub2 : {u : unitInterval | draw u m = k} ⊆ Set.Icc a b := by
    intro u hu
    have hu' : min ⌊(u : ℝ) * m⌋₊ (m - 1) = k := hu
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hx0 : (0 : ℝ) ≤ (u : ℝ) * m := by positivity
    rcases le_total ⌊(u : ℝ) * m⌋₊ (m - 1) with hle | hle
    · rw [min_eq_left hle] at hu'
      have hfl := Nat.floor_le hx0
      have hlt := Nat.lt_floor_add_one ((u : ℝ) * m)
      rw [hu'] at hfl hlt
      refine ⟨?_, ?_⟩
      · show (k : ℝ) / m ≤ u
        rw [div_le_iff₀ hmR]; exact hfl
      · show (u : ℝ) ≤ (k + 1) / m
        rw [le_div_iff₀ hmR]; exact hlt.le
    · rw [min_eq_right hle] at hu'
      have hfl := Nat.floor_le hx0
      have hcast : ((m - 1 : ℕ) : ℝ) ≤ ⌊(u : ℝ) * m⌋₊ := by exact_mod_cast hle
      have hkm : (k : ℝ) = (m : ℝ) - 1 := by
        rw [← hu']; push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
      refine ⟨?_, ?_⟩
      · show (k : ℝ) / m ≤ u
        rw [div_le_iff₀ hmR, hkm]
        have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
        linarith
      · show (u : ℝ) ≤ (k + 1) / m
        rw [le_div_iff₀ hmR, hkm]; nlinarith
  apply le_antisymm
  · calc volume {u : unitInterval | draw u m = k} ≤ volume (Set.Icc a b) := measure_mono hsub2
      _ = ENNReal.ofReal ((m : ℝ)⁻¹) := by rw [unitInterval.volume_Icc, hlen]
  · calc ENNReal.ofReal ((m : ℝ)⁻¹) = volume (Set.Ico a b) := by
          rw [unitInterval.volume_Ico, hlen]
      _ ≤ _ := measure_mono hsub1

/-- The cylinder of coin sequences whose first `K` draws are `v`. -/
lemma draw_zero (u : unitInterval) : draw u 0 = 0 := by
  unfold draw; simp

/-- Shift a coin sequence by `d`. -/
def shift (d : ℕ) (ω : Coins) : Coins := fun i => ω (i + d)

lemma shift_measurable (d : ℕ) : Measurable (shift d) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i + d)

lemma run_shift {α : Type} (s : Sampler α) (ω : Coins) (c d : ℕ) :
    s.run ω (c + d) = ((s.run (shift d ω) c).1, (s.run (shift d ω) c).2 + d) := by
  induction s generalizing c with
  | ret a => rfl
  | draw m k ih =>
    show (k (draw (ω (c + d)) m)).run ω (c + d + 1) = _
    rw [show c + d + 1 = (c + 1) + d by omega, ih]
    rfl

lemma pi_eq (A : Set unitInterval) (s : Finset ℕ) (t : ℕ → Set unitInterval) :
    {ω : Coins | ω 0 ∈ A} ∩ shift 1 ⁻¹' (Set.pi (↑s) t) =
      Set.pi (↑(insert 0 (s.image (· + 1)))) (fun j => if j = 0 then A else t (j - 1)) := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.coe_insert,
    Finset.coe_image, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, shift]
  constructor
  · rintro ⟨h0, h⟩ j hj
    rcases hj with rfl | ⟨i, hi, rfl⟩
    · simpa using h0
    · simpa using h i hi
  · intro h
    refine ⟨by simpa using h 0 (Or.inl rfl), fun i hi => ?_⟩
    simpa using h (i + 1) (Or.inr ⟨i, hi, rfl⟩)

lemma indep (A : Set unitInterval) (hA : MeasurableSet A) (B : Set Coins) (hB : MeasurableSet B) :
    coinLaw ({ω : Coins | ω 0 ∈ A} ∩ shift 1 ⁻¹' B) = volume A * coinLaw B := by
  have hA0 : MeasurableSet {ω : Coins | ω 0 ∈ A} := measurable_pi_apply 0 hA
  have box : ∀ (s : Finset ℕ) (t : ℕ → Set unitInterval), (∀ i, MeasurableSet (t i)) →
      coinLaw ({ω : Coins | ω 0 ∈ A} ∩ shift 1 ⁻¹' (Set.pi (↑s) t)) =
        volume A * ∏ i ∈ s, volume (t i) := by
    intro s t ht
    rw [pi_eq]
    unfold coinLaw
    rw [Measure.infinitePi_pi (μ := fun _ : ℕ => (volume : Measure unitInterval))
      (mt := fun j _ => by show MeasurableSet (if j = 0 then A else t (j - 1)); split_ifs; exacts [hA, ht _])]
    have h0 : (0 : ℕ) ∉ s.image (· + 1) := by simp
    rw [Finset.prod_insert h0, Finset.prod_image (fun a _ b _ h => by simpa using h)]
    simp
  by_cases hv : volume A = 0
  · rw [hv, zero_mul]
    refine le_antisymm ?_ bot_le
    calc coinLaw ({ω : Coins | ω 0 ∈ A} ∩ shift 1 ⁻¹' B)
        ≤ coinLaw ({ω : Coins | ω 0 ∈ A} ∩ shift 1 ⁻¹' (Set.pi (↑(∅ : Finset ℕ)) fun _ => Set.univ)) :=
          measure_mono (by intro ω hω; exact ⟨hω.1, by simp⟩)
      _ = 0 := by rw [box ∅ _ (fun _ => MeasurableSet.univ), hv, zero_mul]
  · have hfin : volume A ≠ ⊤ := measure_ne_top _ _
    set ν : Measure Coins :=
      (volume A)⁻¹ • (coinLaw.restrict {ω : Coins | ω 0 ∈ A}).map (shift 1) with hν
    have hνeq : ν = coinLaw := by
      unfold coinLaw
      refine Measure.eq_infinitePi _ (fun s t ht => ?_)
      rw [hν, Measure.smul_apply, Measure.map_apply (shift_measurable 1)
        (MeasurableSet.pi (Finset.countable_toSet s) fun i _ => ht i),
        Measure.restrict_apply' hA0, Set.inter_comm, box s t ht, smul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel hv hfin, one_mul]
    have h2 : coinLaw B = (volume A)⁻¹ * coinLaw ({ω : Coins | ω 0 ∈ A} ∩ shift 1 ⁻¹' B) := by
      calc coinLaw B = ν B := by rw [hνeq]
        _ = _ := by
          rw [hν, Measure.smul_apply, Measure.map_apply (shift_measurable 1) hB,
            Measure.restrict_apply' hA0, Set.inter_comm, smul_eq_mul]
    rw [h2, ← mul_assoc, ENNReal.mul_inv_cancel hv hfin, one_mul]

lemma shift_preserve (d : ℕ) (B : Set Coins) (hB : MeasurableSet B) :
    coinLaw (shift d ⁻¹' B) = coinLaw B := by
  induction d generalizing B with
  | zero => rfl
  | succ d ih =>
    have hc : shift (d + 1) = shift d ∘ shift 1 := by
      funext ω i; simp only [shift, Function.comp]; congr 1
    have hm : MeasurableSet (shift d ⁻¹' B) := shift_measurable d hB
    rw [hc, Set.preimage_comp]
    have := indep Set.univ MeasurableSet.univ _ hm
    simp only [Set.mem_univ, Set.ofPred_true, Set.univ_inter, measure_univ, one_mul] at this
    rw [this, ih B hB]

lemma main0 {α : Type} (s : Sampler α) (E : α → Prop) :
    MeasurableSet {ω : Coins | E (s.run ω 0).1} ∧
      coinLaw {ω : Coins | E (s.run ω 0).1} = ENNReal.ofReal (s.prob E) := by
  classical
  have : IsProbabilityMeasure coinLaw := by unfold coinLaw; infer_instance
  induction s generalizing E with
  | ret a =>
    by_cases h : E a
    · have : {ω : Coins | E ((Sampler.ret a).run ω 0).1} = Set.univ := by
        ext ω; simpa [Sampler.run] using h
      rw [this]
      refine ⟨MeasurableSet.univ, ?_⟩
      simp [Sampler.prob, Sampler.expect, h]
    · have : {ω : Coins | E ((Sampler.ret a).run ω 0).1} = ∅ := by
        ext ω; simpa [Sampler.run] using h
      rw [this]
      refine ⟨MeasurableSet.empty, ?_⟩
      simp [Sampler.prob, Sampler.expect, h]
  | draw m k ih =>
    have hrun : ∀ ω : Coins, ((Sampler.draw m k).run ω 0).1 =
        ((k (draw (ω 0) m)).run (shift 1 ω) 0).1 := by
      intro ω
      show ((k (draw (ω 0) m)).run ω (0 + 1)).1 = _
      rw [run_shift]
    have hprob : (Sampler.draw m k).prob E =
        if m = 0 then (k 0).prob E else (∑ v ∈ Finset.range m, (k v).prob E) / m := rfl
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have hset : {ω : Coins | E ((Sampler.draw 0 k).run ω 0).1} =
          shift 1 ⁻¹' {ω : Coins | E ((k 0).run ω 0).1} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hrun, draw_zero]
      rw [hset, hprob, if_pos rfl]
      exact ⟨shift_measurable 1 (ih 0 E).1, by rw [shift_preserve 1 _ (ih 0 E).1, (ih 0 E).2]⟩
    · have hset : {ω : Coins | E ((Sampler.draw m k).run ω 0).1} =
          ⋃ v ∈ Finset.range m, ({ω : Coins | ω 0 ∈ {u : unitInterval | draw u m = v}} ∩
            shift 1 ⁻¹' {ω : Coins | E ((k v).run ω 0).1}) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
          Finset.mem_range, hrun, exists_prop]
        constructor
        · intro h; exact ⟨_, draw_lt _ hm, rfl, h⟩
        · rintro ⟨v, _, hv, h⟩; rw [hv]; exact h
      have hmeas : ∀ v ∈ Finset.range m, MeasurableSet ({ω : Coins | ω 0 ∈
          {u : unitInterval | draw u m = v}} ∩ shift 1 ⁻¹' {ω : Coins | E ((k v).run ω 0).1}) :=
        fun v _ => (measurable_pi_apply 0 (level_measurable m v)).inter
          (shift_measurable 1 (ih v E).1)
      rw [hset]
      refine ⟨Finset.measurableSet_biUnion _ hmeas, ?_⟩
      rw [measure_biUnion_finset ?_ hmeas]
      · rw [hprob, if_neg (by omega)]
        have hmR : (0 : ℝ) < m := by exact_mod_cast hm
        calc ∑ v ∈ Finset.range m, coinLaw ({ω : Coins | ω 0 ∈ {u : unitInterval | draw u m = v}} ∩
              shift 1 ⁻¹' {ω : Coins | E ((k v).run ω 0).1})
            = ∑ v ∈ Finset.range m, ENNReal.ofReal ((m : ℝ)⁻¹ * (k v).prob E) := by
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [indep _ (level_measurable m v) _ (ih v E).1,
                level_volume hm (Finset.mem_range.mp hv), (ih v E).2,
                ENNReal.ofReal_mul (by positivity)]
          _ = ENNReal.ofReal (∑ v ∈ Finset.range m, (m : ℝ)⁻¹ * (k v).prob E) :=
              (ENNReal.ofReal_sum_of_nonneg fun v _ =>
                mul_nonneg (by positivity) (Sampler.prob_nonneg _ _)).symm
          _ = _ := by rw [← Finset.mul_sum, inv_mul_eq_div]
      · intro v _ w _ hvw
        refine Set.disjoint_left.mpr fun ω h1 h2 => hvw ?_
        exact h1.1.symm.trans h2.1

theorem coinLaw_run {α : Type} (s : Sampler α) (E : α → Prop) (c : ℕ) :
    MeasurableSet {ω : Coins | E (s.run ω c).1} ∧
      coinLaw {ω : Coins | E (s.run ω c).1} = ENNReal.ofReal (s.prob E) := by
  have hset : {ω : Coins | E (s.run ω c).1} = shift c ⁻¹' {ω : Coins | E (s.run ω 0).1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [show c = 0 + c by omega, run_shift]
    simp
  rw [hset]
  exact ⟨shift_measurable c (main0 s E).1, by rw [shift_preserve c _ (main0 s E).1, (main0 s E).2]⟩

end RS3_AC

open MatroidSensOracle RecoveryStorage3SUM.Sampler

theorem solution {α : Type} (s : Sampler α) (E : α → Prop) (c : ℕ) :
    MeasurableSet {ω : Coins | E (s.run ω c).1} ∧
      coinLaw {ω : Coins | E (s.run ω c).1} = ENNReal.ofReal (s.prob E) :=
  RS3_AC.coinLaw_run s E c
