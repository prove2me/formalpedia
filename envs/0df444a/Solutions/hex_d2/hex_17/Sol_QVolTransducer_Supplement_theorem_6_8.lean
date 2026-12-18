-- Prove2me | solution 1 for QVolTransducer.Supplement.theorem_6_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:42:18.585163+00:00
-- url     : https://prove2.me/submissions/872545fb-cf46-4e6a-abfb-8e379413310c

import Mathlib
import Definitions.hex_a8.hex_61.Def_mm_basic
import Definitions.hex_7a.hex_6b.Def_QVolTransducer_Supplement_measCond

set_option autoImplicit false

open QVolTransducer.Supplement
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace T68Aux

variable {Ω : Type*} [MeasurableSpace Ω]

lemma stationary_of_rev (P : Kernel Ω Ω) [IsMarkovKernel P] (π : Measure Ω)
    (hrev : IsReversibleWrt (fun x => P x) π) (A : Set Ω) (hA : MeasurableSet A) :
    ∫⁻ x, P x A ∂π = π A := by
  have := hrev Set.univ A MeasurableSet.univ hA
  simp only [Measure.restrict_univ] at this
  rw [this]
  simp [measure_univ]

lemma kpow_one (P : Kernel Ω Ω) : kpow P 1 = P := by
  simp [kpow]

lemma kpow_succ_apply (P : Kernel Ω Ω) (t : ℕ) (x : Ω) {A : Set Ω} (hA : MeasurableSet A) :
    kpow P (t + 1) x A = ∫⁻ y, kpow P t y A ∂(P x) := by
  simp only [kpow]
  rw [Kernel.comp_apply' _ _ _ hA]

lemma closed_null (P : Kernel Ω Ω) [IsMarkovKernel P] (π : Measure Ω)
    (hrev : IsReversibleWrt (fun x => P x) π) (S : Set Ω) (hS : MeasurableSet S)
    (hflow : ∫⁻ x in S, P x Sᶜ ∂π = 0) :
    ∀ t, 1 ≤ t → π (S ∩ {x | 0 < kpow P t x Sᶜ}) = 0 := by
  have hmeasN : ∀ t, MeasurableSet {x | 0 < kpow P t x Sᶜ} := fun t =>
    measurableSet_lt measurable_const (Kernel.measurable_coe _ hS.compl)
  have h3 : ∀ᵐ x ∂π, x ∈ S → P x Sᶜ = 0 := by
    have := (lintegral_eq_zero_iff (Kernel.measurable_coe P hS.compl)).mp hflow
    rw [Filter.EventuallyEq, ae_restrict_iff' hS] at this
    exact this
  have h1 : π (S ∩ {x | 0 < P x Sᶜ}) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h3] with x hx
    rintro ⟨hxS, hxpos⟩
    simp only [Set.mem_setOf_eq] at hxpos
    rw [hx hxS] at hxpos
    exact lt_irrefl 0 hxpos
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      simpa [kpow_one] using h1
    · have ih' := ih hpos
      have h2 : ∀ᵐ x ∂π, P x (S ∩ {y | 0 < kpow P t y Sᶜ}) = 0 := by
        have hst := stationary_of_rev P π hrev _ (hS.inter (hmeasN t))
        rw [ih'] at hst
        exact (lintegral_eq_zero_iff (Kernel.measurable_coe P (hS.inter (hmeasN t)))).mp hst
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [h2, h3] with x hx2 hx3
      rintro ⟨hxS, hxpos⟩
      simp only [Set.mem_setOf_eq] at hxpos
      have : kpow P (t + 1) x Sᶜ = 0 := by
        rw [kpow_succ_apply P t x hS.compl]
        rw [lintegral_eq_zero_iff (Kernel.measurable_coe _ hS.compl)]
        have hnull : P x (Sᶜ ∪ (S ∩ {y | 0 < kpow P t y Sᶜ})) = 0 :=
          measure_union_null (hx3 hxS) hx2
        rw [Filter.EventuallyEq, ae_iff]
        apply measure_mono_null _ hnull
        intro y hy
        simp only [Set.mem_setOf_eq, Pi.zero_apply] at hy
        by_cases hyS : y ∈ S
        · right
          exact ⟨hyS, pos_iff_ne_zero.mpr hy⟩
        · left
          exact hyS
      rw [this] at hxpos
      exact lt_irrefl 0 hxpos

lemma exists_closed_point (P : Kernel Ω Ω) [IsMarkovKernel P] (π : Measure Ω)
    (hrev : IsReversibleWrt (fun x => P x) π) (S : Set Ω) (hS : MeasurableSet S)
    (hflow : ∫⁻ x in S, P x Sᶜ ∂π = 0) (hπS : 0 < π S) :
    ∃ x ∈ S, ∀ t, 1 ≤ t → kpow P t x Sᶜ = 0 := by
  have hnull : π (⋃ t : ℕ, S ∩ {x | 0 < kpow P (t + 1) x Sᶜ}) = 0 :=
    measure_iUnion_null (fun t => closed_null P π hrev S hS hflow (t + 1) (by omega))
  by_contra hcon
  push Not at hcon
  have hsub : S ⊆ ⋃ t : ℕ, S ∩ {x | 0 < kpow P (t + 1) x Sᶜ} := by
    intro x hx
    obtain ⟨t, ht, hne⟩ := hcon x hx
    rw [Set.mem_iUnion]
    refine ⟨t - 1, hx, ?_⟩
    simp only [Set.mem_setOf_eq]
    rw [Nat.sub_add_cancel ht]
    exact pos_iff_ne_zero.mpr hne
  have := measure_mono_null hsub hnull
  exact (ne_of_gt hπS) this

section Parts

variable {n : ℕ} (parts : Fin n → Set Ω)

lemma compl_biUnion (hdisj : Pairwise fun i j => Disjoint (parts i) (parts j))
    (hcover : (⋃ j, parts j) = Set.univ) (T : Finset (Fin n)) :
    (⋃ j ∈ T, parts j)ᶜ = ⋃ j ∈ Tᶜ, parts j := by
  ext z
  obtain ⟨k, hk⟩ : ∃ k, z ∈ parts k := by
    have : z ∈ ⋃ j, parts j := hcover ▸ Set.mem_univ z
    exact Set.mem_iUnion.mp this
  have huniq : ∀ j, z ∈ parts j → j = k := fun j hj => by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hj hk
  simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_compl, exists_prop, not_exists, not_and]
  constructor
  · intro h
    exact ⟨k, fun hkT => h k hkT hk, hk⟩
  · rintro ⟨j, hjT, hj⟩ j' hj'T hj'
    have e1 := huniq j hj
    have e2 := huniq j' hj'
    subst e1
    subst e2
    exact hjT hj'T

lemma pdisj (hdisj : Pairwise fun i j => Disjoint (parts i) (parts j)) (T : Finset (Fin n)) :
    Set.PairwiseDisjoint (↑T) parts :=
  fun _ _ _ _ hij => hdisj hij

lemma flow_eq (P : Kernel Ω Ω) (π : Measure Ω) (hmeas : ∀ j, MeasurableSet (parts j))
    (hdisj : Pairwise fun i j => Disjoint (parts i) (parts j))
    (hcover : (⋃ j, parts j) = Set.univ) (T : Finset (Fin n)) :
    ∫⁻ x in ⋃ j ∈ T, parts j, P x (⋃ j ∈ T, parts j)ᶜ ∂π =
      ∑ i ∈ T, ∑ j ∈ Tᶜ, ∫⁻ x in parts i, P x (parts j) ∂π := by
  rw [compl_biUnion parts hdisj hcover T,
    lintegral_biUnion_finset (pdisj parts hdisj T) (fun j _ => hmeas j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← lintegral_finset_sum _ (fun j _ => Kernel.measurable_coe P (hmeas j))]
  apply lintegral_congr
  intro x
  rw [measure_biUnion_finset (pdisj parts hdisj Tᶜ) (fun j _ => hmeas j)]

lemma measure_biUnion' (ν : Measure Ω) (hmeas : ∀ j, MeasurableSet (parts j))
    (hdisj : Pairwise fun i j => Disjoint (parts i) (parts j)) (T : Finset (Fin n)) :
    ν (⋃ j ∈ T, parts j) = ∑ j ∈ T, ν (parts j) :=
  measure_biUnion_finset (pdisj parts hdisj T) (fun j _ => hmeas j)

lemma flow_le (P : Kernel Ω Ω) [IsMarkovKernel P] (π : Measure Ω) (i j : Fin n) :
    ∫⁻ x in parts i, P x (parts j) ∂π ≤ π (parts i) := by
  calc ∫⁻ x in parts i, P x (parts j) ∂π ≤ ∫⁻ x in parts i, 1 ∂π := by
        apply lintegral_mono
        intro x
        exact prob_le_one
    _ = π (parts i) := by simp

lemma flow_symm (P : Kernel Ω Ω) (π : Measure Ω) (hrev : IsReversibleWrt (fun x => P x) π)
    (hmeas : ∀ j, MeasurableSet (parts j)) (i j : Fin n) :
    ∫⁻ x in parts i, P x (parts j) ∂π = ∫⁻ x in parts j, P x (parts i) ∂π :=
  hrev (parts i) (parts j) (hmeas i) (hmeas j)

lemma flow_null (P : Kernel Ω Ω) (π : Measure Ω) (hrev : IsReversibleWrt (fun x => P x) π)
    (hmeas : ∀ j, MeasurableSet (parts j)) (i j : Fin n) (hj : π (parts j) = 0) :
    ∫⁻ x in parts i, P x (parts j) ∂π = 0 := by
  rw [flow_symm parts P π hrev hmeas i j]
  exact setLIntegral_measure_zero _ _ hj

end Parts

end T68Aux

open Classical in
theorem solution {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (μ : Measure Ω) (P : Kernel Ω Ω) [IsMarkovKernel P] (π : Measure Ω) [IsProbabilityMeasure π]
    (hrev : IsReversibleWrt (fun x => P x) π) (hirr : IsIrreducibleWrt P μ)
    {n : ℕ} (parts : Fin n → Set Ω) (hmeas : ∀ j, MeasurableSet (parts j))
    (hdisj : Pairwise fun i j => Disjoint (parts i) (parts j)) (hcover : (⋃ j, parts j) = Set.univ)
    (hpos : ∀ j, 0 < μ (parts j)) :
    MarkovMixing.Irreducible (inducedP P π parts) ∧
    MarkovMixing.DetailedBalance (inducedP P π parts) (inducedStat π parts) ∧
    measCond (fun x => P x) π ≤ finCond (inducedP P π parts) (inducedStat π parts) := by

  classical
  set flow : Fin n → Fin n → ℝ≥0∞ := fun i j => ∫⁻ x in parts i, P x (parts j) ∂π with hflowdef
  have hfin : ∀ i j, flow i j ≠ ⊤ := fun i j =>
    ne_top_of_le_ne_top (measure_ne_top π _) (T68Aux.flow_le parts P π i j)
  have hπ'pos : ∀ i : InducedIdx π parts, 0 < (π (parts i.1)).toReal :=
    fun i => ENNReal.toReal_pos (ne_of_gt i.2) (measure_ne_top π _)
  have hPi : ∀ i j : InducedIdx π parts,
      inducedStat π parts i * inducedP P π parts i j = (flow i.1 j.1).toReal := by
    intro i j
    simp only [inducedStat, inducedP, hflowdef]
    have := (hπ'pos i).ne'
    field_simp
  have hP'nn : ∀ i j, 0 ≤ inducedP P π parts i j :=
    fun i j => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine ⟨?_, ?_, ?_⟩
  · -- irreducibility
    have hpow_nn : ∀ t i j, 0 ≤ (inducedP P π parts ^ t) i j := by
      intro t
      induction t with
      | zero =>
        intro i j
        rw [pow_zero, Matrix.one_apply]
        split_ifs <;> norm_num
      | succ t ih =>
        intro i j
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg (fun k _ => mul_nonneg (ih i k) (hP'nn k j))
    intro i j
    by_contra hcon
    push Not at hcon
    set B : Finset (InducedIdx π parts) :=
      Finset.univ.filter (fun b => ∃ t, 0 < (inducedP P π parts ^ t) i b) with hBdef
    have hiB : i ∈ B := by
      rw [hBdef, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, 0, by simp [Matrix.one_apply]⟩
    have hjB : j ∉ B := by
      rw [hBdef, Finset.mem_filter]
      rintro ⟨_, t, ht⟩
      exact absurd (hcon t) (not_le.mpr ht)
    have hclosed : ∀ b ∈ B, ∀ c ∉ B, flow b.1 c.1 = 0 := by
      intro b hb c hc
      have hP0 : inducedP P π parts b c = 0 := by
        by_contra hne
        have hposbc : 0 < inducedP P π parts b c := lt_of_le_of_ne (hP'nn b c) (Ne.symm hne)
        rw [hBdef, Finset.mem_filter] at hb hc
        obtain ⟨_, t, ht⟩ := hb
        apply hc
        refine ⟨Finset.mem_univ _, t + 1, ?_⟩
        rw [pow_succ, Matrix.mul_apply]
        calc 0 < (inducedP P π parts ^ t) i b * inducedP P π parts b c := mul_pos ht hposbc
          _ ≤ ∑ k, (inducedP P π parts ^ t) i k * inducedP P π parts k c :=
            Finset.single_le_sum (f := fun k => (inducedP P π parts ^ t) i k * inducedP P π parts k c)
              (fun k _ => mul_nonneg (hpow_nn t i k) (hP'nn k c)) (Finset.mem_univ b)
      simp only [inducedP] at hP0
      rw [div_eq_zero_iff] at hP0
      rcases hP0 with h | h
      · rcases (ENNReal.toReal_eq_zero_iff _).mp h with h' | h'
        · exact h'
        · exact absurd h' (hfin b.1 c.1)
      · exact absurd h (hπ'pos b).ne'
    set T : Finset (Fin n) := B.map (Function.Embedding.subtype _) with hT
    set S := ⋃ k ∈ T, parts k with hSdef
    have hS : MeasurableSet S := Finset.measurableSet_biUnion _ (fun k _ => hmeas k)
    have hflow0 : ∫⁻ x in S, P x Sᶜ ∂π = 0 := by
      rw [hSdef, T68Aux.flow_eq parts P π hmeas hdisj hcover T]
      apply Finset.sum_eq_zero
      intro k hk
      apply Finset.sum_eq_zero
      intro l hl
      by_cases hlpos : 0 < π (parts l)
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hk
        have hlB : (⟨l, hlpos⟩ : InducedIdx π parts) ∉ B := by
          intro h
          apply Finset.mem_compl.mp hl
          exact Finset.mem_map.mpr ⟨_, h, rfl⟩
        exact hclosed b hb ⟨l, hlpos⟩ hlB
      · exact T68Aux.flow_null parts P π hrev hmeas k l (le_antisymm (not_lt.mp hlpos) zero_le)
    have hiS : parts i.1 ⊆ S := by
      rw [hSdef]
      exact Set.subset_biUnion_of_mem (u := parts) (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨i, hiB, rfl⟩))
    have hπS : 0 < π S := lt_of_lt_of_le i.2 (measure_mono hiS)
    obtain ⟨x, _, hx⟩ := T68Aux.exists_closed_point P π hrev S hS hflow0 hπS
    have hjS : parts j.1 ⊆ Sᶜ := by
      rw [hSdef, T68Aux.compl_biUnion parts hdisj hcover T]
      apply Set.subset_biUnion_of_mem (u := parts)
      rw [Finset.mem_coe, Finset.mem_compl]
      intro h
      obtain ⟨b, hb, hbj⟩ := Finset.mem_map.mp h
      have : b = j := Subtype.ext hbj
      rw [this] at hb
      exact hjB hb
    obtain ⟨t, ht1, htpos⟩ := hirr.2 x (parts j.1) (hmeas j.1) (hpos j.1)
    have hle := measure_mono (μ := kpow P t x) hjS
    rw [hx t ht1] at hle
    exact (ne_of_gt htpos) (le_antisymm hle zero_le)
  · -- detailed balance
    intro i j
    rw [hPi, hPi]
    simp only [hflowdef]
    rw [T68Aux.flow_symm parts P π hrev hmeas]
  · -- conductance
    unfold finCond
    apply le_iInf₂
    intro A hA
    set T : Finset (Fin n) := A.map (Function.Embedding.subtype _) with hT
    set S := ⋃ k ∈ T, parts k with hSdef
    have hS : MeasurableSet S := Finset.measurableSet_biUnion _ (fun k _ => hmeas k)
    have reidx : ∀ f : Fin n → ℝ≥0∞, (∀ j, π (parts j) = 0 → f j = 0) →
        ∑ j ∈ Tᶜ, f j = ∑ y ∈ Aᶜ, f y.1 := by
      intro f hf
      rw [← Finset.sum_filter_of_ne (p := fun j => 0 < π (parts j))]
      · symm
        apply Finset.sum_bij (fun (y : InducedIdx π parts) _ => y.1)
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_compl]
          refine ⟨?_, y.2⟩
          intro hmem
          obtain ⟨a, ha, hay⟩ := Finset.mem_map.mp hmem
          have : a = y := Subtype.ext hay
          rw [this] at ha
          exact Finset.mem_compl.mp hy ha
        · intro a _ b _ hab
          exact Subtype.ext hab
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_compl] at hj
          refine ⟨⟨j, hj.2⟩, ?_, rfl⟩
          rw [Finset.mem_compl]
          intro hmem
          apply hj.1
          exact Finset.mem_map.mpr ⟨_, hmem, rfl⟩
        · intro y _
          rfl
      · intro j _ hne
        by_contra hcon
        exact hne (hf j (le_antisymm (not_lt.mp hcon) zero_le))
    have hsumT : ∀ f : Fin n → ℝ≥0∞, ∑ j ∈ T, f j = ∑ y ∈ A, f y.1 := by
      intro f
      rw [hT, Finset.sum_map]
      rfl
    have hπS : π S = ∑ y ∈ A, π (parts y.1) := by
      rw [hSdef, T68Aux.measure_biUnion' parts π hmeas hdisj T, hsumT]
    have hπSc : π Sᶜ = ∑ y ∈ Aᶜ, π (parts y.1) := by
      rw [hSdef, T68Aux.compl_biUnion parts hdisj hcover T,
        T68Aux.measure_biUnion' parts π hmeas hdisj Tᶜ]
      exact reidx (fun j => π (parts j)) (fun j h => h)
    have hflowS : ∫⁻ x in S, P x Sᶜ ∂π = ∑ x ∈ A, ∑ y ∈ Aᶜ, flow x.1 y.1 := by
      rw [hSdef, T68Aux.flow_eq parts P π hmeas hdisj hcover T, hsumT]
      apply Finset.sum_congr rfl
      intro x _
      exact reidx (fun j => flow x.1 j) (fun j h => T68Aux.flow_null parts P π hrev hmeas x.1 j h)
    have hA1 : ENNReal.ofReal (∑ x ∈ A, inducedStat π parts x) = π S := by
      rw [hπS]
      simp only [inducedStat]
      rw [← ENNReal.toReal_sum (fun y _ => measure_ne_top π _),
        ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr (fun y _ => measure_ne_top π _))]
    have hA2 : ENNReal.ofReal (∑ x ∈ Aᶜ, inducedStat π parts x) = π Sᶜ := by
      rw [hπSc]
      simp only [inducedStat]
      rw [← ENNReal.toReal_sum (fun y _ => measure_ne_top π _),
        ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr (fun y _ => measure_ne_top π _))]
    have hA3 : ENNReal.ofReal (∑ x ∈ A, ∑ y ∈ Aᶜ, inducedStat π parts x * inducedP P π parts x y) =
        ∫⁻ x in S, P x Sᶜ ∂π := by
      simp only [hPi]
      rw [hflowS, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg))]
      apply Finset.sum_congr rfl
      intro x _
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
      apply Finset.sum_congr rfl
      intro y _
      exact ENNReal.ofReal_toReal (hfin _ _)
    have hcond : MeasurableSet S ∧ 0 < π S ∧ π S < 1 :=
      ⟨hS, by rw [← hA1]; exact ENNReal.ofReal_pos.mpr hA.1,
        by rw [← hA1]; exact ENNReal.ofReal_lt_one.mpr hA.2⟩
    calc measCond (fun x => P x) π ≤ (∫⁻ x in S, P x Sᶜ ∂π) / min (π S) (π Sᶜ) :=
          iInf₂_le (f := fun (B : Set Ω) (_ : MeasurableSet B ∧ 0 < π B ∧ π B < 1) =>
            (∫⁻ x in B, P x Bᶜ ∂π) / min (π B) (π Bᶜ)) S hcond
      _ = _ := by rw [← hA3, ← hA1, ← hA2, ENNReal.ofReal_min]
