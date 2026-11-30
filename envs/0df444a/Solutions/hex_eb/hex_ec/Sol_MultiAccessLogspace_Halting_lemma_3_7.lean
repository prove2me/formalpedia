-- Prove2me | solution 1 for MultiAccessLogspace.Halting.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:51:22.841244+00:00
-- url     : https://prove2.me/submissions/c207f686-3870-4f56-a969-0700c74aad0e

import Mathlib
import Definitions.hex_e3.hex_72.Def_MultiAccessLogspace_Halting_Rulers

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace L37
open MultiAccessLogspace.Halting

def pre (x : ℕ → ℕ) (N : ℕ) : List ℕ := (List.range N).map x
def shift (s : ℕ) (x : ℕ → ℕ) : ℕ → ℕ := fun i => x (s + i)
def Cb (b k : ℕ) (x : ℕ → ℕ) (N : ℕ) : Prop := (∀ i < N, x i ≤ k) ∧ IsHyperruler b k (pre x N)
def Good (b k : ℕ) (x : ℕ → ℕ) : Prop := ∃ N, k < x N ∧ Cb b k x N
def D (b k : ℕ) : ℕ → (ℕ → ℕ) → Prop
  | 0, x => Good b k x
  | m+1, x => ∃ N, Cb b k x N ∧ x N = k+1 ∧ D b k m (shift (N+1) x)

lemma pre_add (x : ℕ → ℕ) (a c : ℕ) : pre x (a + c) = pre x a ++ pre (shift a x) c := by
  simp [pre, shift, List.range_add, List.map_append, List.map_map, Function.comp_def]

lemma D_struct (b k : ℕ) : ∀ m x, D b k m x → ∃ (blocks : List (List ℕ)) (E : ℕ),
    blocks.length = m+1 ∧ (∀ B ∈ blocks, IsHyperruler b k B) ∧ k < x E ∧
    (∀ i < E, x i ≤ k+1) ∧ pre x E = List.intercalate [k+1] blocks := by
  intro m
  induction m with
  | zero =>
    rintro x ⟨N, hN, hC, hH⟩
    refine ⟨[pre x N], N, rfl, by simpa using hH, hN, fun i hi => (hC i hi).trans (Nat.le_succ _), ?_⟩
    simp [List.intercalate_singleton]
  | succ m ih =>
    rintro x ⟨N, ⟨hC, hH⟩, hxN, hD⟩
    obtain ⟨bl, E, hlen, hbl, hE, hle, hpre⟩ := ih _ hD
    obtain ⟨B', bl', rfl⟩ : ∃ B' bl', bl = B' :: bl' := by
      cases bl with
      | nil => simp at hlen
      | cons B' bl' => exact ⟨B', bl', rfl⟩
    refine ⟨pre x N :: B' :: bl', N + 1 + E, by simpa using hlen, ?_, hE, ?_, ?_⟩
    · intro B hB
      simp only [List.mem_cons] at hB
      rcases hB with rfl | hB
      · exact hH
      · exact hbl B (by simpa using hB)
    · intro i hi
      rcases lt_trichotomy i N with h | rfl | h
      · exact (hC i h).trans (Nat.le_succ _)
      · omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = N + 1 + j := ⟨i - (N+1), by omega⟩
        exact hle j (by omega)
    · rw [pre_add, hpre, List.intercalate_cons_cons]
      simp [pre, List.range_succ, hxN]

lemma good_succ (b k : ℕ) (hb : 1 ≤ b) (x : ℕ → ℕ) (hD : D b k (b-1) x)
    (hex : ∃ n, k + 1 < x n) : Good b (k+1) x := by
  classical
  obtain ⟨bl, E, hlen, hbl, hE, hle, hpre⟩ := D_struct b k _ x hD
  refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi => ?_, ?_⟩
  · have := Nat.find_min hex hi; omega
  · have hEN : E ≤ Nat.find hex := by
      by_contra h
      have := hle _ (not_le.mp h)
      have := Nat.find_spec hex
      omega
    obtain ⟨c, hc⟩ : ∃ c, Nat.find hex = E + c := ⟨_, (Nat.add_sub_cancel' hEN).symm⟩
    refine ⟨bl, pre (shift E x) c, by omega, hbl, ?_, ?_⟩
    · intro a ha
      simp only [pre, shift, List.mem_map, List.mem_range] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      have := Nat.find_min hex (show E + j < Nat.find hex by omega)
      omega
    · rw [hc, pre_add, hpre]

lemma good_zero (b : ℕ) (x : ℕ → ℕ) (hex : ∃ n, 0 < x n) : Good b 0 x := by
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi => ?_, ?_⟩
  · have := Nat.find_min hex hi; omega
  · show ∀ a ∈ pre x _, a = 0
    intro a ha
    simp only [pre, List.mem_map, List.mem_range] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    have := Nat.find_min hex hj
    omega


lemma meas_of_dep (S : Set (ℕ → ℕ)) (n : ℕ)
    (h : ∀ x y, (∀ i < n, x i = y i) → x ∈ S → y ∈ S) : MeasurableSet S := by
  let π : (ℕ → ℕ) → (Fin n → ℕ) := fun x i => x i
  have hπ : Measurable π := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  have : S = π ⁻¹' (π '' S) := by
    ext y
    constructor
    · intro hy; exact ⟨y, hy, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      refine h x y (fun i hi => ?_) hx
      exact congrFun hxy ⟨i, hi⟩
  rw [this]
  exact hπ (MeasurableSet.of_discrete)

lemma pre_congr (x y : ℕ → ℕ) (N : ℕ) (h : ∀ i < N, x i = y i) : pre x N = pre y N := by
  unfold pre
  exact List.map_congr_left (fun a ha => h a (List.mem_range.mp ha))

lemma Cb_congr (b k : ℕ) (x y : ℕ → ℕ) (N : ℕ) (h : ∀ i < N, x i = y i) :
    Cb b k x N → Cb b k y N := by
  rintro ⟨h1, h2⟩
  refine ⟨fun i hi => (h i hi) ▸ h1 i hi, ?_⟩
  rwa [← pre_congr x y N h]

lemma measurable_shift (s : ℕ) : Measurable (shift s) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

lemma measSet_Cb_gt (b k N : ℕ) : MeasurableSet {x : ℕ → ℕ | k < x N ∧ Cb b k x N} := by
  apply meas_of_dep _ (N+1)
  rintro x y h ⟨h1, h2⟩
  refine ⟨(h N (by omega)) ▸ h1, Cb_congr b k x y N (fun i hi => h i (by omega)) h2⟩

lemma measSet_Cb_eq (b k N : ℕ) : MeasurableSet {x : ℕ → ℕ | Cb b k x N ∧ x N = k + 1} := by
  apply meas_of_dep _ (N+1)
  rintro x y h ⟨h1, h2⟩
  refine ⟨Cb_congr b k x y N (fun i hi => h i (by omega)) h1, (h N (by omega)) ▸ h2⟩

lemma measSet_Good (b k : ℕ) : MeasurableSet {x : ℕ → ℕ | Good b k x} := by
  have : {x : ℕ → ℕ | Good b k x} = ⋃ N, {x : ℕ → ℕ | k < x N ∧ Cb b k x N} := by
    ext x; simp [Good]
  rw [this]; exact MeasurableSet.iUnion (fun N => measSet_Cb_gt b k N)

lemma measSet_D (b k : ℕ) : ∀ m, MeasurableSet {x : ℕ → ℕ | D b k m x}
  | 0 => measSet_Good b k
  | m+1 => by
    have : {x : ℕ → ℕ | D b k (m+1) x} =
        ⋃ N, {x : ℕ → ℕ | Cb b k x N ∧ x N = k + 1} ∩ shift (N+1) ⁻¹' {x | D b k m x} := by
      ext x; simp [D, and_assoc]
    rw [this]
    exact MeasurableSet.iUnion (fun N => (measSet_Cb_eq b k N).inter
      (measurable_shift _ (measSet_D b k m)))


section Prob
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

lemma dep_eq (S : Set (ℕ → ℕ)) (n : ℕ)
    (h : ∀ x y, (∀ i < n, x i = y i) → x ∈ S → y ∈ S) :
    S = (fun x (i : Fin n) => x i) ⁻¹' ((fun x (i : Fin n) => x i) '' S) := by
  ext y
  constructor
  · intro hy; exact ⟨y, hy, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    exact h x y (fun i hi => congrFun hxy ⟨i, hi⟩) hx

omit [IsProbabilityMeasure P] in
lemma split (H : ℕ → Ω → ℕ) (hm : ∀ i, Measurable (H i)) (hind : iIndepFun H P) (M : ℕ)
    (S : Set (ℕ → ℕ)) (hS : ∀ x y, (∀ i < M, x i = y i) → x ∈ S → y ∈ S)
    (T : Set (ℕ → ℕ)) (hT : MeasurableSet T) :
    P ({ω | (fun i => H i ω) ∈ S} ∩ {ω | (fun i => H (M + i) ω) ∈ T}) =
      P {ω | (fun i => H i ω) ∈ S} * P {ω | (fun i => H (M + i) ω) ∈ T} := by
  have hI := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (H i) inferInstance)
    (fun i => measurable_iff_comap_le.1 (hm i)) ((iIndepFun_iff_iIndep _ _ _).1 hind)
    (S := Set.Iio M) (T := Set.Ici M)
    (Set.disjoint_left.2 (fun a h1 h2 => by simp at h1 h2; omega))
  rw [Indep_iff] at hI
  apply hI
  · have hmeas : Measurable[⨆ i ∈ Set.Iio M, MeasurableSpace.comap (H i) inferInstance]
        (fun ω (i : Fin M) => H i ω) := by
      refine @measurable_pi_lambda _ _ _ (_) _ _ (fun i => ?_)
      exact measurable_iff_comap_le.2
        (le_iSup₂ (f := fun j (_ : j ∈ Set.Iio M) => MeasurableSpace.comap (H j) inferInstance)
          (i : ℕ) (by simp))
    have : {ω | (fun i => H i ω) ∈ S} =
        (fun ω (i : Fin M) => H i ω) ⁻¹' ((fun x (i : Fin M) => x i) '' S) := by
      conv_lhs => rw [dep_eq S M hS]
      rfl
    rw [this]
    exact hmeas MeasurableSet.of_discrete
  · have hmeas : Measurable[⨆ i ∈ Set.Ici M, MeasurableSpace.comap (H i) inferInstance]
        (fun ω i => H (M + i) ω) := by
      refine @measurable_pi_lambda _ _ _ (_) _ _ (fun i => ?_)
      exact measurable_iff_comap_le.2
        (le_iSup₂ (f := fun j (_ : j ∈ Set.Ici M) => MeasurableSpace.comap (H j) inferInstance)
          (M + i) (by simp))
    exact hmeas hT


def Hyp (d : ℕ) (δ : ℝ) (H : ℕ → Ω → ℕ) : Prop :=
  (∀ i, Measurable (H i)) ∧ iIndepFun H P ∧
    ∀ i h, h ≤ d + 1 → P {ω | h ≤ H i ω} = ENNReal.ofReal (δ ^ h)

omit [IsProbabilityMeasure P] in
lemma Hyp.shift {d : ℕ} {δ : ℝ} {H : ℕ → Ω → ℕ} (hH : Hyp P d δ H) (s : ℕ) :
    Hyp P d δ (fun i => H (s + i)) :=
  ⟨fun i => hH.1 (s + i), hH.2.1.precomp (add_right_injective s),
    fun i h hh => hH.2.2 (s + i) h hh⟩

omit [IsProbabilityMeasure P] in
lemma tail_cond {d : ℕ} {δ : ℝ} {H : ℕ → Ω → ℕ} (hH : Hyp P d δ H) (N : ℕ)
    (S : Set (ℕ → ℕ)) (hS : ∀ x y, (∀ i < N, x i = y i) → x ∈ S → y ∈ S) (h : ℕ)
    (hh : h ≤ d + 1) :
    P ({ω | (fun i => H i ω) ∈ S} ∩ {ω | h ≤ H N ω}) =
      P {ω | (fun i => H i ω) ∈ S} * ENNReal.ofReal (δ ^ h) := by
  have := split P H hH.1 hH.2.1 N S hS {y | h ≤ y 0}
    (meas_of_dep _ 1 (fun x y hxy hx => by simpa [hxy 0 (by omega)] using hx))
  simp only [Set.mem_ofPred_eq, add_zero] at this
  rw [this, hH.2.2 N h hh]

lemma all_le_null {d : ℕ} {δ : ℝ} (hδ0 : 0 < δ) {H : ℕ → Ω → ℕ} (hH : Hyp P d δ H) (j : ℕ)
    (hj : j ≤ d) : P {ω | ∀ n, H n ω ≤ j} = 0 := by
  set r : ℝ≥0∞ := 1 - ENNReal.ofReal (δ ^ (j + 1))
  have hr : r < 1 := by
    apply ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hfin : ∀ M, P {ω | ∀ n < M, H n ω ≤ j} = r ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hsp := split P H hH.1 hH.2.1 M {y | ∀ n < M, y n ≤ j}
        (fun x y hxy hx n hn => (hxy n hn) ▸ hx n hn) {y | y 0 ≤ j}
        (meas_of_dep _ 1 (fun x y hxy hx => by simpa [hxy 0 (by omega)] using hx))
      simp only [Set.mem_ofPred_eq, add_zero] at hsp
      have hset : {ω | ∀ n < M + 1, H n ω ≤ j} =
          {ω | ∀ n < M, H n ω ≤ j} ∩ {ω | H M ω ≤ j} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · intro h; exact ⟨fun n hn => h n (by omega), h M (by omega)⟩
        · rintro ⟨h1, h2⟩ n hn
          rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | rfl
          · exact h1 n h
          · exact h2
      have hc : {ω | H M ω ≤ j} = {ω | j + 1 ≤ H M ω}ᶜ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]; omega
      have hmeasM : MeasurableSet {ω | j + 1 ≤ H M ω} :=
        hH.1 M (MeasurableSet.of_discrete (s := {n : ℕ | j + 1 ≤ n}))
      rw [hset, hsp, ih, hc, prob_compl_eq_one_sub hmeasM, hH.2.2 M (j+1) (by omega), pow_succ r]
  have hle : ∀ M, P {ω | ∀ n, H n ω ≤ j} ≤ r ^ M := fun M =>
    (measure_mono (fun ω (hω : ∀ n, H n ω ≤ j) n (_ : n < M) => hω n)).trans (hfin M).le
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr) hle)
    zero_le


lemma D_bound {d : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (b k : ℕ) (hk : k + 1 ≤ d) (c : ℝ≥0∞)
    (IH : ∀ H : ℕ → Ω → ℕ, Hyp P d δ H → P {ω | ¬ Good b k (fun i => H i ω)} ≤ c) :
    ∀ (m : ℕ) (H : ℕ → Ω → ℕ), Hyp P d δ H →
      P {ω | ¬ D b k m (fun i => H i ω)} ≤ ((m : ℝ≥0∞) + 1) * c + (m : ℝ≥0∞) * ENNReal.ofReal δ := by
  intro m
  induction m with
  | zero => intro H hH; simpa [D] using IH H hH
  | succ m ih =>
    intro H hH
    set f : ℝ≥0∞ := ((m : ℝ≥0∞) + 1) * c + (m : ℝ≥0∞) * ENNReal.ofReal δ with hf
    have hdepA : ∀ N, ∀ x y : ℕ → ℕ, (∀ i < N + 1, x i = y i) →
        x ∈ {y : ℕ → ℕ | Cb b k y N ∧ k + 1 ≤ y N} → y ∈ {y : ℕ → ℕ | Cb b k y N ∧ k + 1 ≤ y N} := by
      rintro N x y h ⟨h1, h2⟩
      exact ⟨Cb_congr b k x y N (fun i hi => h i (by omega)) h1, (h N (by omega)) ▸ h2⟩
    have hdepC : ∀ N, ∀ x y : ℕ → ℕ, (∀ i < N, x i = y i) →
        x ∈ {y : ℕ → ℕ | Cb b k y N} → y ∈ {y : ℕ → ℕ | Cb b k y N} :=
      fun N x y h hx => Cb_congr b k x y N h hx
    set A : ℕ → Set Ω := fun N => {ω | (fun i => H i ω) ∈ {y : ℕ → ℕ | Cb b k y N ∧ k + 1 ≤ y N}}
      with hA
    have hAmeas : ∀ N, MeasurableSet (A N) := fun N =>
      (measurable_pi_lambda _ hH.1) (meas_of_dep _ _ (hdepA N))
    have hdisj : Pairwise (Function.onFun Disjoint A) := by
      intro N N' hne
      refine Set.disjoint_left.2 (fun ω h1 h2 => ?_)
      rcases lt_or_gt_of_ne hne with h | h
      · have := h2.1.1 N h; have := h1.2; omega
      · have := h1.1.1 N' h; have := h2.2; omega
    have hsum : ∑' N, P (A N) ≤ 1 :=
      (tsum_meas_le_meas_iUnion_of_disjoint P hAmeas hdisj).trans prob_le_one
    have h1 : ∀ N, P (A N ∩ {ω | k + 2 ≤ H N ω}) = ENNReal.ofReal δ * P (A N) := by
      intro N
      have e1 : A N ∩ {ω | k + 2 ≤ H N ω} =
          {ω | (fun i => H i ω) ∈ {y : ℕ → ℕ | Cb b k y N}} ∩ {ω | k + 2 ≤ H N ω} := by
        ext ω
        simp only [hA, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
      have e2 : A N = {ω | (fun i => H i ω) ∈ {y : ℕ → ℕ | Cb b k y N}} ∩ {ω | k + 1 ≤ H N ω} := by
        ext ω; simp only [hA, Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [e1, e2, tail_cond P hH N _ (hdepC N) _ (by omega),
        tail_cond P hH N _ (hdepC N) _ (by omega), pow_succ, ENNReal.ofReal_mul (by positivity)]
      ring
    have h2 : ∀ N, P (A N ∩ {ω | ¬ D b k m (shift (N + 1) (fun i => H i ω))}) ≤ P (A N) * f := by
      intro N
      have := split P H hH.1 hH.2.1 (N + 1) _ (hdepA N) {y | ¬ D b k m y} (measSet_D b k m).compl
      have e : A N ∩ {ω | ¬ D b k m (shift (N + 1) (fun i => H i ω))} =
          {ω | (fun i => H i ω) ∈ {y : ℕ → ℕ | Cb b k y N ∧ k + 1 ≤ y N}} ∩
            {ω | (fun i => H (N + 1 + i) ω) ∈ {y | ¬ D b k m y}} := rfl
      have e2 : P {ω | (fun i => H (N + 1 + i) ω) ∈ {y | ¬ D b k m y}} ≤ f := by
        have h3 := ih (fun i => H (N + 1 + i)) (Hyp.shift P hH (N + 1))
        exact h3
      rw [e, this]
      exact mul_le_mul_right e2 _
    have hsub : {ω | ¬ D b k (m + 1) (fun i => H i ω)} ⊆ {ω | ¬ Good b k (fun i => H i ω)} ∪
        ((⋃ N, A N ∩ {ω | k + 2 ≤ H N ω}) ∪
          ⋃ N, A N ∩ {ω | ¬ D b k m (shift (N + 1) (fun i => H i ω))}) := by
      intro ω hω
      by_cases hg : Good b k (fun i => H i ω)
      · obtain ⟨N, hN, hC⟩ := hg
        right
        simp only at hN
        by_cases h2 : k + 2 ≤ H N ω
        · left; exact Set.mem_iUnion.2 ⟨N, ⟨hC, hN⟩, h2⟩
        · right
          refine Set.mem_iUnion.2 ⟨N, ⟨hC, hN⟩, fun hD => hω ⟨N, hC, by show H N ω = k + 1; omega, hD⟩⟩
      · left; exact hg
    calc P {ω | ¬ D b k (m + 1) (fun i => H i ω)}
        ≤ P ({ω | ¬ Good b k (fun i => H i ω)} ∪
          ((⋃ N, A N ∩ {ω | k + 2 ≤ H N ω}) ∪
            ⋃ N, A N ∩ {ω | ¬ D b k m (shift (N + 1) (fun i => H i ω))})) := measure_mono hsub
      _ ≤ P {ω | ¬ Good b k (fun i => H i ω)} + (∑' N, P (A N ∩ {ω | k + 2 ≤ H N ω}) +
            ∑' N, P (A N ∩ {ω | ¬ D b k m (shift (N + 1) (fun i => H i ω))})) :=
          (measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans
            (add_le_add (measure_iUnion_le _) (measure_iUnion_le _))))
      _ ≤ c + (ENNReal.ofReal δ * ∑' N, P (A N) + (∑' N, P (A N)) * f) := by
          gcongr
          · exact IH H hH
          · rw [← ENNReal.tsum_mul_left]; exact le_of_eq (tsum_congr h1)
          · rw [← ENNReal.tsum_mul_right]; exact ENNReal.tsum_le_tsum h2
      _ ≤ c + (ENNReal.ofReal δ * 1 + 1 * f) := by gcongr
      _ = (((m + 1 : ℕ) : ℝ≥0∞) + 1) * c + ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ := by
          rw [hf]; push_cast; ring

def Sb (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => b + b * Sb b k

lemma main {d : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (b : ℕ) (hb : 1 ≤ b) : ∀ k, k ≤ d →
    ∀ H : ℕ → Ω → ℕ, Hyp P d δ H →
      P {ω | ¬ Good b k (fun i => H i ω)} ≤ ENNReal.ofReal δ * (Sb b k : ℝ≥0∞)
  | 0, hk, H, hH => by
    have : P {ω | ¬ Good b 0 (fun i => H i ω)} ≤ P {ω | ∀ n, H n ω ≤ 0} := by
      apply measure_mono
      intro ω hω n
      by_contra hn
      exact hω (good_zero b _ ⟨n, by omega⟩)
    rw [all_le_null P hδ0 hH 0 (by omega)] at this
    exact this.trans zero_le
  | k + 1, hk, H, hH => by
    have IH := main (d := d) hδ0 b hb k (by omega)
    have hDb := D_bound P hδ0 b k hk _ IH (b - 1) H hH
    have hsub : {ω | ¬ Good b (k + 1) (fun i => H i ω)} ⊆
        {ω | ¬ D b k (b - 1) (fun i => H i ω)} ∪ {ω | ∀ n, H n ω ≤ k + 1} := by
      intro ω hω
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_forall, not_le] at hn
      exact hω (good_succ b k hb _ hn.1 hn.2)
    have hb' : ((b - 1 : ℕ) : ℝ≥0∞) + 1 = b := by
      have : b - 1 + 1 = b := Nat.sub_add_cancel hb
      exact_mod_cast this
    calc P {ω | ¬ Good b (k + 1) (fun i => H i ω)}
        ≤ P {ω | ¬ D b k (b - 1) (fun i => H i ω)} + P {ω | ∀ n, H n ω ≤ k + 1} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ (((b - 1 : ℕ) : ℝ≥0∞) + 1) * (ENNReal.ofReal δ * (Sb b k : ℝ≥0∞)) +
            ((b - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ + 0 := by
          rw [all_le_null P hδ0 hH (k + 1) hk]; gcongr
      _ ≤ (b : ℝ≥0∞) * (ENNReal.ofReal δ * (Sb b k : ℝ≥0∞)) + (b : ℝ≥0∞) * ENNReal.ofReal δ := by
          rw [hb', add_zero]
          gcongr
          exact_mod_cast Nat.sub_le b 1
      _ = ENNReal.ofReal δ * (Sb b (k + 1) : ℝ≥0∞) := by
          simp only [Sb]; push_cast; ring

lemma Sb_le (b : ℕ) (hb : 2 ≤ b) : ∀ k, Sb b k + 2 ≤ 2 * b ^ k
  | 0 => by simp [Sb]
  | k + 1 => by
    have ih := Sb_le b hb k
    simp only [Sb, pow_succ]
    nlinarith

end Prob

end L37

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open MultiAccessLogspace.Halting in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d b : ℕ) (hb : 2 ≤ b) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (H : ℕ → Ω → ℕ)
    (hmeas : ∀ i, Measurable (H i))
    (hindep : iIndepFun H P)
    (hident : ∀ i j, IdentDistrib (H i) (H j) P P)
    (htail : ∀ i h, h ≤ d + 1 → P {ω | h ≤ H i ω} = ENNReal.ofReal (δ ^ h)) :
    P {ω | ¬ ∃ N, d < H N ω ∧ (∀ i < N, H i ω ≤ d) ∧
        IsHyperruler b d ((List.range N).map fun i => H i ω)} ≤
      ENNReal.ofReal (2 * δ * (b : ℝ) ^ d) := by
  have hH : L37.Hyp P d δ H := ⟨hmeas, hindep, htail⟩
  have h1 := L37.main P hδ0 b (by omega) d le_rfl H hH
  refine (h1 : P {ω | ¬ L37.Good b d (fun i => H i ω)} ≤ _).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hδ0.le]
  apply ENNReal.ofReal_le_ofReal
  have hS : (L37.Sb b d : ℝ) ≤ 2 * (b : ℝ) ^ d := by
    have := L37.Sb_le b hb d
    exact_mod_cast (by omega : L37.Sb b d ≤ 2 * b ^ d)
  nlinarith
