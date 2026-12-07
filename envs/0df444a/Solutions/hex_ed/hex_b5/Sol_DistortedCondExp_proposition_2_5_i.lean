-- Prove2me | solution 1 for DistortedCondExp.proposition_2_5_i
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T17:18:12.251798+00:00
-- url     : https://prove2.me/submissions/424489ab-3be0-4d1b-b68a-0433b8087e13

import Mathlib
import Definitions.hex_f3.hex_71.Def_DistortedCondExp_Distortion

open MeasureTheory Set
open DistortedCondExp

private lemma integral_Ioc_eq_of_const {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ y ∈ Ioc a b, f y = c) :
    IntegrableOn f (Ioc a b) volume ∧ ∫ y in Ioc a b, f y = (b - a) * c := by
  have hint_c : IntegrableOn (fun _ : ℝ => c) (Ioc a b) volume :=
    integrableOn_const (by simp)
  have hint : IntegrableOn f (Ioc a b) volume :=
    hint_c.congr_fun (fun y hy => (hf y hy).symm) measurableSet_Ioc
  refine ⟨hint, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc hf, setIntegral_const]
  rw [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

private lemma integral_Ioi_piecewise {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ)
    (ha : Monotone a) (ha0 : 0 ≤ a ⟨0, hn⟩) {f : ℝ → ℝ}
    (hhi : ∀ y, a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y → f y = 0)
    (h0 : ∀ y ∈ Ioc 0 (a ⟨0, hn⟩), f y = b ⟨0, hn⟩)
    (hstep : ∀ (k : Fin n) (hk : (k : ℕ) + 1 < n),
      ∀ y ∈ Ioc (a k) (a ⟨(k : ℕ) + 1, hk⟩), f y = b ⟨(k : ℕ) + 1, hk⟩) :
    ∫ y in Ioi (0 : ℝ), f y =
      ∑ k : Fin n, a k * (b k - if h : (k : ℕ) + 1 < n then b ⟨(k : ℕ) + 1, h⟩ else 0) := by
  have hprefix : ∀ (m : ℕ) (hm : m < n),
      IntegrableOn f (Ioc 0 (a ⟨m, hm⟩)) volume ∧
      ∫ y in Ioc 0 (a ⟨m, hm⟩), f y =
        a ⟨m, hm⟩ * b ⟨m, hm⟩ +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < m),
            a k * (b k - if h : (k : ℕ) + 1 < n then b ⟨(k : ℕ) + 1, h⟩ else 0) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0' : ∀ y ∈ Ioc 0 (a ⟨0, hm⟩), f y = b ⟨0, hm⟩ := h0
      rcases integral_Ioc_eq_of_const ha0 h0' with ⟨hint, heq⟩
      refine ⟨hint, ?_⟩
      have hfilt : Finset.univ.filter (fun k : Fin n => (k : ℕ) < 0) = ∅ := by
        ext k; simp
      rw [hfilt, Finset.sum_empty, add_zero, heq, sub_zero]
    | succ m ih =>
      intro hm1
      have hm : m < n := Nat.lt_of_succ_lt hm1
      rcases ih hm with ⟨hint_m, heq_m⟩
      have hle_0m : 0 ≤ a ⟨m, hm⟩ := ha0.trans (ha (Fin.mk_le_mk.mpr (Nat.zero_le m)))
      have hle_m1 : a ⟨m, hm⟩ ≤ a ⟨m + 1, hm1⟩ := ha (Fin.mk_le_mk.mpr (Nat.le_succ m))
      rcases integral_Ioc_eq_of_const hle_m1 (hstep ⟨m, hm⟩ hm1) with ⟨hint_step, heq_step⟩
      have hunion : Ioc 0 (a ⟨m + 1, hm1⟩) =
          Ioc 0 (a ⟨m, hm⟩) ∪ Ioc (a ⟨m, hm⟩) (a ⟨m + 1, hm1⟩) :=
        (Set.Ioc_union_Ioc_eq_Ioc hle_0m hle_m1).symm
      have hdisj : Disjoint (Ioc 0 (a ⟨m, hm⟩)) (Ioc (a ⟨m, hm⟩) (a ⟨m + 1, hm1⟩)) :=
        Set.Ioc_disjoint_Ioc_of_le le_rfl
      refine ⟨?_, ?_⟩
      · rw [hunion]
        exact hint_m.union hint_step
      · rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint_m hint_step, heq_m, heq_step]
        have hfilt : Finset.univ.filter (fun k : Fin n => (k : ℕ) < m + 1) =
            insert ⟨m, hm⟩ (Finset.univ.filter (fun k : Fin n => (k : ℕ) < m)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨m, hm⟩ : Fin n) ∉ Finset.univ.filter (fun k : Fin n => (k : ℕ) < m) := by
          simp
        rw [hfilt, Finset.sum_insert hnotmem]
        simp only [hm1, ↓reduceDIte]
        ring
  have hn1 : n - 1 < n := Nat.sub_lt hn Nat.one_pos
  rcases hprefix (n - 1) hn1 with ⟨hint_pre, heq_pre⟩
  have hle_last : 0 ≤ a ⟨n - 1, hn1⟩ := ha0.trans (ha (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hint_tail : IntegrableOn f (Ioi (a ⟨n - 1, hn1⟩)) volume := by
    have h0' : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi (a ⟨n - 1, hn1⟩)) volume :=
      integrableOn_zero
    exact h0'.congr_fun (fun y hy => (hhi y hy).symm) measurableSet_Ioi
  have htail_zero : ∫ y in Ioi (a ⟨n - 1, hn1⟩), f y = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy => hhi y hy), integral_zero]
  have hunion : Ioi (0 : ℝ) = Ioc 0 (a ⟨n - 1, hn1⟩) ∪ Ioi (a ⟨n - 1, hn1⟩) :=
    (Set.Ioc_union_Ioi_eq_Ioi hle_last).symm
  have hdisj : Disjoint (Ioc 0 (a ⟨n - 1, hn1⟩)) (Ioi (a ⟨n - 1, hn1⟩)) :=
    Set.Ioc_disjoint_Ioi le_rfl
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint_pre hint_tail, htail_zero, add_zero,
    heq_pre]
  have huniv : (Finset.univ : Finset (Fin n)) =
      insert ⟨n - 1, hn1⟩ (Finset.univ.filter (fun k : Fin n => (k : ℕ) < n - 1)) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
      true_iff]
    omega
  have hnotmem : (⟨n - 1, hn1⟩ : Fin n) ∉
      Finset.univ.filter (fun k : Fin n => (k : ℕ) < n - 1) := by
    simp
  conv_rhs => rw [huniv, Finset.sum_insert hnotmem]
  have hnotlt : ¬ (n - 1 + 1 < n) := by omega
  simp only [hnotlt, ↓reduceDIte, sub_zero]

private lemma prob_real_univ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : μ.real (Set.univ : Set Ω) = 1 := by
  simp [Measure.real_def]

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (φ : ℝ → ℝ) (hφ : IsDistortion φ) :
    (∀ (n : ℕ) (xv : Fin n → ℝ) (η : Ω → ℝ), Measurable η → (∀ ω, 0 ≤ η ω) →
      (∀ ω, ∃ k, η ω = xv k) →
      distortedExp μ φ η =
        ∑ k : Fin n, (xv ∘ Tuple.sort xv) k *
          (φ (μ.real {ω | (xv ∘ Tuple.sort xv) k ≤ η ω}) -
            (if h : (k : ℕ) + 1 < n then
              φ (μ.real {ω | (xv ∘ Tuple.sort xv) ⟨(k : ℕ) + 1, h⟩ ≤ η ω})
            else φ 0))) ∧
    (∀ (n : ℕ) (xv : Fin n → ℝ) (η : Ω → ℝ) (g : ℝ → ℝ), StrictMono xv → InI g →
      Measurable η → (∀ ω, ∃ k, η ω = xv k) →
      distortedExp μ φ (fun ω => g (η ω)) =
        ∑ k : Fin n, g (xv k) *
          (φ (μ.real {ω | xv k ≤ η ω}) -
            (if h : (k : ℕ) + 1 < n then φ (μ.real {ω | xv ⟨(k : ℕ) + 1, h⟩ ≤ η ω})
            else φ 0))) := by
  have hnonempty : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have huniv : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty _
    have h1 : μ Set.univ = 1 := measure_univ
    rw [huniv, measure_empty] at h1
    exact zero_ne_one h1
  have hφ0 : φ 0 = 0 := hφ.2.2.1
  constructor
  · intro n xv η _ hη0 hηv
    obtain ⟨ω₀⟩ := hnonempty
    obtain ⟨k₀, _⟩ := hηv ω₀
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 k₀)
    set y : Fin n → ℝ := xv ∘ Tuple.sort xv
    have hy_mono : Monotone y := Tuple.monotone_sort xv
    have hηy : ∀ ω, ∃ k : Fin n, η ω = y k := by
      intro ω
      obtain ⟨k, hk⟩ := hηv ω
      refine ⟨(Tuple.sort xv).symm k, ?_⟩
      simp [y, hk]
    set a : Fin n → ℝ := fun k => max 0 (y k)
    set b : Fin n → ℝ := fun k => φ (μ.real {ω | y k ≤ η ω})
    have ha_mono : Monotone a := fun i j hij => max_le_max_left 0 (hy_mono hij)
    have ha0 : 0 ≤ a ⟨0, hn⟩ := le_max_left 0 _
    have hhi : ∀ t, a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < t →
        φ (μ.real {ω | t ≤ η ω}) = 0 := by
      intro t ht
      have hempty : {ω | t ≤ η ω} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        obtain ⟨k, hk⟩ := hηy ω
        rw [hk]
        have hle : y k ≤ y ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
          hy_mono (Fin.mk_le_mk.mpr (by omega))
        exact lt_of_le_of_lt (hle.trans (le_max_right 0 _)) ht
      rw [hempty, measureReal_empty, hφ0]
    have h0 : ∀ t ∈ Ioc 0 (a ⟨0, hn⟩), φ (μ.real {ω | t ≤ η ω}) = b ⟨0, hn⟩ := by
      intro t ht
      have hpos : 0 < a ⟨0, hn⟩ := lt_of_lt_of_le ht.1 ht.2
      have hy0_eq : a ⟨0, hn⟩ = y ⟨0, hn⟩ := by
        simp only [a] at hpos ⊢
        exact max_eq_right (le_of_lt (by
          by_contra hle
          push Not at hle
          rw [max_eq_left hle] at hpos
          exact lt_irrefl 0 hpos))
      have hset1 : {ω | t ≤ η ω} = Set.univ := by
        ext ω
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        obtain ⟨k, hk⟩ := hηy ω
        rw [hk]
        exact ht.2.trans (hy0_eq.le.trans (hy_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))))
      have hset2 : {ω | y ⟨0, hn⟩ ≤ η ω} = Set.univ := by
        ext ω
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        obtain ⟨k, hk⟩ := hηy ω
        rw [hk]
        exact hy_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))
      simp only [b, hset1, hset2]
    have hstep : ∀ (k : Fin n) (hk : (k : ℕ) + 1 < n),
        ∀ t ∈ Ioc (a k) (a ⟨(k : ℕ) + 1, hk⟩),
          φ (μ.real {ω | t ≤ η ω}) = b ⟨(k : ℕ) + 1, hk⟩ := by
      intro k hk t ht
      have hpos : 0 < a ⟨(k : ℕ) + 1, hk⟩ :=
        lt_of_le_of_lt (le_max_left 0 (y k)) (lt_of_lt_of_le ht.1 ht.2)
      have hy1_eq : a ⟨(k : ℕ) + 1, hk⟩ = y ⟨(k : ℕ) + 1, hk⟩ := by
        simp only [a] at hpos ⊢
        exact max_eq_right (le_of_lt (by
          by_contra hle
          push Not at hle
          rw [max_eq_left hle] at hpos
          exact lt_irrefl 0 hpos))
      have hset : {ω | t ≤ η ω} = {ω | y ⟨(k : ℕ) + 1, hk⟩ ≤ η ω} := by
        ext ω
        simp only [mem_ofPred_eq]
        constructor
        · intro hle
          obtain ⟨j, hj⟩ := hηy ω
          rw [hj] at hle ⊢
          have hlt : y k < y j := lt_of_le_of_lt (le_max_right 0 (y k)) (lt_of_lt_of_le ht.1 hle)
          have hkj : (k : ℕ) < (j : ℕ) := by
            by_contra hge
            push_neg at hge
            exact not_lt_of_ge (hy_mono (Fin.mk_le_mk.mpr hge)) hlt
          exact hy_mono (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hkj))
        · intro hle
          exact (ht.2.trans hy1_eq.le).trans hle
      simp only [b, hset]
    change ∫ t in Ioi (0 : ℝ), φ (μ.real {ω | t ≤ η ω}) = _
    rw [integral_Ioi_piecewise hn a b ha_mono ha0 hhi h0 hstep]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hφ0]
    by_cases hyk : 0 ≤ y k
    · simp only [a, max_eq_right hyk, b]
    · push_neg at hyk
      have hsetk : {ω | y k ≤ η ω} = Set.univ := by
        ext ω
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact (le_of_lt hyk).trans (hη0 ω)
      have hk1 : (k : ℕ) + 1 < n := by
        obtain ⟨j, hj⟩ := hηy ω₀
        have hlt : y k < y j := lt_of_lt_of_le hyk (hj ▸ hη0 ω₀)
        have hkj : (k : ℕ) < (j : ℕ) := by
          by_contra hge
          push_neg at hge
          exact not_lt_of_ge (hy_mono (Fin.mk_le_mk.mpr hge)) hlt
        omega
      have hsetk1 : {ω | y ⟨(k : ℕ) + 1, hk1⟩ ≤ η ω} = Set.univ := by
        ext ω
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        obtain ⟨j, hj⟩ := hηy ω
        rw [hj]
        have hlt : y k < y j := lt_of_lt_of_le hyk (hj ▸ hη0 ω)
        have hkj : (k : ℕ) < (j : ℕ) := by
          by_contra hge
          push_neg at hge
          exact not_lt_of_ge (hy_mono (Fin.mk_le_mk.mpr hge)) hlt
        exact hy_mono (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hkj))
      simp only [hk1, ↓reduceDIte, b, hsetk, hsetk1, sub_self, mul_zero]
  · intro n xv η g hxv hg _ hηv
    obtain ⟨ω₀⟩ := hnonempty
    obtain ⟨k₀, _⟩ := hηv ω₀
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 k₀)
    set a : Fin n → ℝ := fun k => g (xv k)
    set b : Fin n → ℝ := fun k => φ (μ.real {ω | xv k ≤ η ω})
    have ha_mono : Monotone a := fun i j hij => hg.2.1 (hxv.monotone hij)
    have ha0 : 0 ≤ a ⟨0, hn⟩ := hg.2.2.1 (xv ⟨0, hn⟩)
    have hhi : ∀ t, a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < t →
        φ (μ.real {ω | t ≤ g (η ω)}) = 0 := by
      intro t ht
      have hempty : {ω | t ≤ g (η ω)} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        obtain ⟨k, hk⟩ := hηv ω
        rw [hk]
        have hle : g (xv k) ≤ g (xv ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) :=
          ha_mono (Fin.mk_le_mk.mpr (by omega))
        exact lt_of_le_of_lt hle ht
      rw [hempty, measureReal_empty, hφ0]
    have h0 : ∀ t ∈ Ioc 0 (a ⟨0, hn⟩), φ (μ.real {ω | t ≤ g (η ω)}) = b ⟨0, hn⟩ := by
      intro t ht
      have hset1 : {ω | t ≤ g (η ω)} = Set.univ := by
        ext ω
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        obtain ⟨k, hk⟩ := hηv ω
        rw [hk]
        exact ht.2.trans (ha_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
      have hset2 : {ω | xv ⟨0, hn⟩ ≤ η ω} = Set.univ := by
        ext ω
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        obtain ⟨k, hk⟩ := hηv ω
        rw [hk]
        exact hxv.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      simp only [b, hset1, hset2]
    have hstep : ∀ (k : Fin n) (hk : (k : ℕ) + 1 < n),
        ∀ t ∈ Ioc (a k) (a ⟨(k : ℕ) + 1, hk⟩),
          φ (μ.real {ω | t ≤ g (η ω)}) = b ⟨(k : ℕ) + 1, hk⟩ := by
      intro k hk t ht
      have hset : {ω | t ≤ g (η ω)} = {ω | xv ⟨(k : ℕ) + 1, hk⟩ ≤ η ω} := by
        ext ω
        simp only [mem_ofPred_eq]
        constructor
        · intro hle
          obtain ⟨j, hj⟩ := hηv ω
          rw [hj] at hle ⊢
          have hlt : a k < a j := lt_of_lt_of_le ht.1 hle
          have hkj : (k : ℕ) < (j : ℕ) := by
            by_contra hge
            push_neg at hge
            exact not_lt_of_ge (ha_mono (Fin.mk_le_mk.mpr hge)) hlt
          exact hxv.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hkj))
        · intro hle
          exact ht.2.trans (hg.2.1 hle)
      simp only [b, hset]
    change ∫ t in Ioi (0 : ℝ), φ (μ.real {ω | t ≤ g (η ω)}) = _
    rw [integral_Ioi_piecewise hn a b ha_mono ha0 hhi h0 hstep]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [a, b, hφ0]
