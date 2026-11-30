-- Prove2me | solution 1 for MultiAccessLogspace.Halting.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:48:58.265826+00:00
-- url     : https://prove2.me/submissions/80ce4d48-da28-4a79-a0d6-d69e72539a3a

import Mathlib
import Definitions.hex_e3.hex_72.Def_MultiAccessLogspace_Halting_Rulers

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open MultiAccessLogspace.Halting

namespace Lemma34Aux

theorem exists_split (x : ℕ) : ∀ l : List ℕ, ∃ B₀ : List ℕ, ∃ rest : List (List ℕ),
    B₀ <+: l ∧ (B₀ :: rest).length = l.count x + 1 ∧
    (∀ B ∈ B₀ :: rest, B <:+: l ∧ x ∉ B) ∧ l = List.intercalate [x] (B₀ :: rest)
  | [] => ⟨[], [], by simp, by simp, by simp, by simp⟩
  | a :: l => by
    obtain ⟨B₀, rest, hpre, hlen, hB, heq⟩ := exists_split x l
    by_cases hax : a = x
    · subst hax
      refine ⟨[], B₀ :: rest, List.nil_prefix, ?_, ?_, ?_⟩
      · simp only [List.length_cons] at hlen ⊢
        simp [hlen]
      · intro B hB'
        rcases List.mem_cons.1 hB' with rfl | hB'
        · simp
        · obtain ⟨h1, h2⟩ := hB B hB'
          exact ⟨h1.trans (List.suffix_cons _ _).isInfix, h2⟩
      · rw [List.intercalate_cons_cons, ← heq]; simp
    · refine ⟨a :: B₀, rest, List.cons_prefix_cons.2 ⟨rfl, hpre⟩, ?_, ?_, ?_⟩
      · simp only [List.length_cons] at hlen ⊢
        rw [List.count_cons_of_ne hax]; exact hlen
      · intro B hB'
        rcases List.mem_cons.1 hB' with rfl | hB'
        · refine ⟨(List.cons_prefix_cons.2 ⟨rfl, hpre⟩).isInfix, ?_⟩
          simp only [List.mem_cons, not_or]
          exact ⟨fun h => hax h.symm, (hB B₀ (by simp)).2⟩
        · obtain ⟨h1, h2⟩ := hB B (List.mem_cons_of_mem _ hB')
          exact ⟨h1.trans (List.suffix_cons _ _).isInfix, h2⟩
      · rw [List.intercalate_cons_cons_left, ← heq]

/-- Combinatorial core: if no infix bounded by `h` contains `h` at least `b` times, then the
sequence is a hyporuler. -/
theorem isHyporuler_of_noBad (b : ℕ) (hb : 1 ≤ b) : ∀ (d : ℕ) (l : List ℕ),
    (∀ a ∈ l, 1 ≤ a ∧ a ≤ d) →
    (∀ w, w <:+: l → ∀ h, (∀ a ∈ w, a ≤ h) → w.count h < b) → IsHyporuler b d l
  | 0, l, hl, _ => by
    show l = []
    rcases l with _ | ⟨a, l⟩
    · rfl
    · have := hl a (by simp); omega
  | d + 1, l, hl, hno => by
    obtain ⟨B₀, rest, _, hlen, hB, heq⟩ := exists_split (d + 1) l
    refine ⟨B₀ :: rest, by simp, ?_, ?_, heq⟩
    · have := hno l (List.infix_refl l) (d + 1) (fun a ha => (hl a ha).2)
      rw [hlen]; omega
    · intro B hBm
      obtain ⟨hinf, hnot⟩ := hB B hBm
      apply isHyporuler_of_noBad b hb d B
      · intro a ha
        have h1 := hl a (hinf.subset ha)
        have : a ≠ d + 1 := fun h => hnot (h ▸ ha)
        omega
      · intro w hw h hwh
        exact hno w (hw.trans hinf) h hwh


/-- Backward scan event: reading the list from its head, at least `k` occurrences of `h` occur
before the first entry outside `{1, …, h}`. -/
def FevL (h : ℕ) : ℕ → List ℕ∞ → Prop
  | 0, _ => True
  | _ + 1, [] => False
  | k + 1, a :: l => (a = (h : ℕ∞) ∧ FevL h k l) ∨
      ((∃ g : ℕ, 1 ≤ g ∧ g < h ∧ a = (g : ℕ∞)) ∧ FevL h (k + 1) l)

theorem fevL_of (h : ℕ) : ∀ u : List ℕ, (∀ a ∈ u, 1 ≤ a ∧ a ≤ h) →
    ∀ k, k ≤ u.count h → ∀ t, FevL h k (u.map (fun a : ℕ => (a : ℕ∞)) ++ t)
  | [], _, k, hk, t => by
    simp at hk; subst hk; simp [FevL]
  | a :: u, hu, k, hk, t => by
    rcases k with _ | k
    · simp [FevL]
    have hu' : ∀ a ∈ u, 1 ≤ a ∧ a ≤ h := fun x hx => hu x (by simp [hx])
    by_cases hah : a = h
    · subst hah
      simp only [List.count_cons_self] at hk
      left
      exact ⟨rfl, fevL_of a u hu' k (by omega) t⟩
    · rw [List.count_cons_of_ne hah] at hk
      right
      have ha := hu a (by simp)
      refine ⟨⟨a, ha.1, by omega, rfl⟩, fevL_of h u hu' (k + 1) hk t⟩

theorem exists_first {h : ℕ} : ∀ v : List ℕ, h ∈ v → ∃ v1 v2, v = v1 ++ h :: v2 ∧ h ∉ v1
  | [], hv => by simp at hv
  | a :: v, hv => by
    by_cases hah : a = h
    · exact ⟨[], v, by simp [hah], by simp⟩
    · have : h ∈ v := by
        rcases List.mem_cons.1 hv with h' | h'
        · exact absurd h'.symm hah
        · exact h'
      obtain ⟨v1, v2, rfl, hn⟩ := exists_first v this
      exact ⟨a :: v1, v2, by simp, by simp [hn, Ne.symm hah]⟩

theorem bad_split (b d : ℕ) (hb : 1 ≤ b) (l : List ℕ) (hl : ∀ a ∈ l, 1 ≤ a ∧ a ≤ d)
    (hbad : ¬ IsHyporuler b d l) :
    ∃ pre h suf, l = pre ++ h :: suf ∧ 1 ≤ h ∧ h ≤ d ∧
      FevL h (b - 1) (pre.reverse.map (fun a : ℕ => (a : ℕ∞))) := by
  by_contra hcon
  apply hbad
  apply isHyporuler_of_noBad b hb d l hl
  intro w hw h hwh
  by_contra hlt
  have hlt := not_lt.1 hlt
  obtain ⟨p, s, hps⟩ := hw
  have hmem : h ∈ w.reverse := by
    rw [List.mem_reverse, ← List.count_pos_iff]; omega
  obtain ⟨v1, v2, hv, hn⟩ := exists_first w.reverse hmem
  have hw' : w = v2.reverse ++ h :: v1.reverse := by
    rw [← List.reverse_reverse w, hv]; simp
  have hcnt : w.count h = v2.count h + 1 := by
    rw [hw']; simp [List.count_eq_zero_of_not_mem hn]
  apply hcon
  refine ⟨p ++ v2.reverse, h, v1.reverse ++ s, ?_, ?_, ?_, ?_⟩
  · rw [← hps, hw']; simp
  · exact (hl h (by rw [← hps]; simp [hw'])).1
  · exact (hl h (by rw [← hps]; simp [hw'])).2
  · simp only [List.reverse_append, List.reverse_reverse, List.map_append]
    apply fevL_of h v2 _ (b - 1) (by omega)
    intro a ha
    have hal : a ∈ l := by rw [← hps]; simp [hw', ha]
    exact ⟨(hl a hal).1, hwh a (by rw [hw']; simp [ha])⟩


theorem mass_range {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℕ∞) (hY : Measurable Y) (D : ℕ)
    (hmass : ∀ g : ℕ, 1 ≤ g → g ≤ D → P {ω | Y ω = (g : ℕ∞)} = (2 : ℝ≥0∞)⁻¹ ^ g) :
    ∀ h, h ≤ D → P {ω | ∃ g : ℕ, 1 ≤ g ∧ g ≤ h ∧ Y ω = (g : ℕ∞)} + (2 : ℝ≥0∞)⁻¹ ^ h = 1
  | 0, _ => by
    have : {ω | ∃ g : ℕ, 1 ≤ g ∧ g ≤ 0 ∧ Y ω = (g : ℕ∞)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨g, h1, h2, -⟩; omega
    rw [this]; simp
  | h + 1, hh => by
    have hset : {ω | ∃ g : ℕ, 1 ≤ g ∧ g ≤ h + 1 ∧ Y ω = (g : ℕ∞)} =
        {ω | ∃ g : ℕ, 1 ≤ g ∧ g ≤ h ∧ Y ω = (g : ℕ∞)} ∪ {ω | Y ω = ((h + 1 : ℕ) : ℕ∞)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨g, h1, h2, h3⟩
        rcases Nat.lt_or_ge g (h + 1) with hg | hg
        · exact Or.inl ⟨g, h1, by omega, h3⟩
        · right; rw [h3]; congr 1; omega
      · rintro (⟨g, h1, h2, h3⟩ | h3)
        · exact ⟨g, h1, by omega, h3⟩
        · exact ⟨h + 1, by omega, le_rfl, h3⟩
    have hdisj : Disjoint {ω | ∃ g : ℕ, 1 ≤ g ∧ g ≤ h ∧ Y ω = (g : ℕ∞)}
        {ω | Y ω = ((h + 1 : ℕ) : ℕ∞)} := by
      rw [Set.disjoint_left]
      rintro ω ⟨g, h1, h2, h3⟩ h4
      have h4 : Y ω = ((h + 1 : ℕ) : ℕ∞) := h4
      rw [h3] at h4
      have := Nat.cast_injective h4
      omega
    rw [hset, measure_union hdisj (hY (measurableSet_singleton _)),
      hmass (h + 1) (by omega) hh, add_assoc, pow_succ, ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]
    exact mass_range P Y hY D hmass h (by omega)

theorem indep_one_family {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N n : ℕ}
    (Y : Fin N → Ω → ℕ∞) (hm : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (j : Fin N) (e : Fin n → Fin N) (he : ∀ i, e i ≠ j) :
    IndepFun (Y j) (fun ω i => Y (e i) ω) P := by
  have h1 := hind.indepFun_finset {j} (Finset.univ.image e) (by
    rw [Finset.disjoint_singleton_left]; simp only [Finset.mem_image, Finset.mem_univ, true_and,
      not_exists]; exact he) hm
  have hφ : Measurable (fun g : ↥({j} : Finset (Fin N)) → ℕ∞ => g ⟨j, by simp⟩) :=
    measurable_pi_apply _
  have hψ : Measurable (fun g : ↥(Finset.univ.image e) → ℕ∞ =>
      fun i : Fin n => g ⟨e i, by simp⟩) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  exact h1.comp hφ hψ

theorem indep_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (X : Ω → ℕ∞) (Z : Ω → (Fin n → ℕ∞)) (hXZ : IndepFun X Z P) (s : Set ℕ∞)
    (A : Set (Fin n → ℕ∞)) :
    P (X ⁻¹' s ∩ Z ⁻¹' A) = P (X ⁻¹' s) * P (Z ⁻¹' A) :=
  hXZ.measure_inter_preimage_eq_mul s A (MeasurableSet.of_discrete) (MeasurableSet.of_discrete)


theorem fev_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℕ) (hh : 1 ≤ h) : ∀ (n : ℕ) (Y : Fin n → Ω → ℕ∞), (∀ i, Measurable (Y i)) →
    iIndepFun Y P →
    (∀ i, ∀ g : ℕ, 1 ≤ g → g ≤ h → P {ω | Y i ω = (g : ℕ∞)} = (2 : ℝ≥0∞)⁻¹ ^ g) →
    ∀ k, P {ω | FevL h k (List.ofFn (fun i => Y i ω)).reverse} ≤ (2 : ℝ≥0∞)⁻¹ ^ k
  | _, _, _, _, _, 0 => by simp only [pow_zero]; exact prob_le_one
  | 0, Y, _, _, _, k + 1 => by
    have : {ω | FevL h (k + 1) (List.ofFn (fun i => Y i ω)).reverse} = ∅ := by
      ext ω; simp [FevL]
    rw [this]; simp
  | n + 1, Y, hm, hind, hmass, k + 1 => by
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    set Z : Ω → (Fin n → ℕ∞) := fun ω i => Y i.castSucc ω with hZ
    set X : Ω → ℕ∞ := Y (Fin.last n) with hX
    have hXZ : IndepFun X Z P :=
      indep_one_family Y hm hind (Fin.last n) Fin.castSucc (fun i => Fin.castSucc_ne_last i)
    let A : ℕ → Set (Fin n → ℕ∞) := fun k => {z | FevL (h' + 1) k (List.ofFn z).reverse}
    let Nset : Set ℕ∞ := {a | ∃ g : ℕ, 1 ≤ g ∧ g ≤ h' ∧ a = (g : ℕ∞)}
    have hsub : {ω | FevL (h' + 1) (k + 1) (List.ofFn (fun i => Y i ω)).reverse} ⊆
        (X ⁻¹' {((h' + 1 : ℕ) : ℕ∞)} ∩ Z ⁻¹' A k) ∪ (X ⁻¹' Nset ∩ Z ⁻¹' A (k + 1)) := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append] at hω
      simp only [List.reverse_singleton, List.singleton_append, FevL] at hω
      rcases hω with ⟨h1, h2⟩ | ⟨⟨g, hg1, hg2, hg3⟩, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨⟨g, hg1, by omega, hg3⟩, h2⟩
    have hindZ : iIndepFun (fun i : Fin n => Y i.castSucc) P :=
      hind.precomp (Fin.castSucc_injective n)
    have IH : ∀ k, P (Z ⁻¹' A k) ≤ (2 : ℝ≥0∞)⁻¹ ^ k := fun k =>
      fev_bound P (h' + 1) hh n (fun i => Y i.castSucc) (fun i => hm _) hindZ
        (fun i => hmass _) k
    have hN : P (X ⁻¹' Nset) + (2 : ℝ≥0∞)⁻¹ ^ h' = 1 :=
      mass_range P X (hm _) (h' + 1) (hmass _) h' (by omega)
    have hXh : P (X ⁻¹' {((h' + 1 : ℕ) : ℕ∞)}) = (2 : ℝ≥0∞)⁻¹ ^ (h' + 1) :=
      hmass _ (h' + 1) (by omega) le_rfl
    calc P {ω | FevL (h' + 1) (k + 1) (List.ofFn (fun i => Y i ω)).reverse}
        ≤ P ((X ⁻¹' {((h' + 1 : ℕ) : ℕ∞)} ∩ Z ⁻¹' A k) ∪ (X ⁻¹' Nset ∩ Z ⁻¹' A (k + 1))) :=
          measure_mono hsub
      _ ≤ P (X ⁻¹' {((h' + 1 : ℕ) : ℕ∞)} ∩ Z ⁻¹' A k) + P (X ⁻¹' Nset ∩ Z ⁻¹' A (k + 1)) :=
          measure_union_le _ _
      _ = (2 : ℝ≥0∞)⁻¹ ^ (h' + 1) * P (Z ⁻¹' A k) + P (X ⁻¹' Nset) * P (Z ⁻¹' A (k + 1)) := by
          rw [indep_mul X Z hXZ, indep_mul X Z hXZ, hXh]
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (h' + 1) * (2 : ℝ≥0∞)⁻¹ ^ k +
            P (X ⁻¹' Nset) * (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
          gcongr
          · exact IH k
          · exact IH (k + 1)
      _ = (P (X ⁻¹' Nset) + (2 : ℝ≥0∞)⁻¹ ^ h') * (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by ring
      _ = (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by rw [hN, one_mul]


/-- The bad event at coordinate `j`. -/
def Ev {Ω : Type*} {N : ℕ} (b d : ℕ) (H : Fin N → Ω → ℕ∞) (j : Fin N) : Set Ω :=
  {ω | ∃ h : ℕ, 1 ≤ h ∧ h ≤ d ∧ H j ω = (h : ℕ∞) ∧
    FevL h (b - 1) ((List.ofFn fun i => H i ω).take j).reverse}

theorem ev_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d b N : ℕ) (H : Fin N → Ω → ℕ∞) (hmeas : ∀ i, Measurable (H i))
    (hindep : iIndepFun H P)
    (hmass : ∀ i, ∀ h : ℕ, 1 ≤ h → h ≤ d → P {ω | H i ω = (h : ℕ∞)} = (2 : ℝ≥0∞)⁻¹ ^ h)
    (j : Fin N) : P (Ev b d H j) ≤ (2 : ℝ≥0∞)⁻¹ ^ (b - 1) := by
  let e : Fin j → Fin N := Fin.castLE j.isLt.le
  let Z : Ω → (Fin j → ℕ∞) := fun ω i => H (e i) ω
  have hXZ : IndepFun (H j) Z P :=
    indep_one_family H hmeas hindep j e (fun i => by
      intro hc; have := congrArg Fin.val hc; simp [e] at this; omega)
  let A : ℕ → Set (Fin j → ℕ∞) := fun h => {z | FevL h (b - 1) (List.ofFn z).reverse}
  have hsub : Ev b d H j ⊆ ⋃ h ∈ Finset.Icc 1 d, (H j ⁻¹' {(h : ℕ∞)} ∩ Z ⁻¹' A h) := by
    intro ω ⟨h, h1, h2, h3, h4⟩
    simp only [Set.mem_iUnion, Finset.mem_Icc]
    refine ⟨h, ⟨h1, h2⟩, h3, ?_⟩
    show FevL h (b - 1) (List.ofFn (Z ω)).reverse
    have : List.ofFn (Z ω) = (List.ofFn fun i => H i ω).take j :=
      Fin.ofFn_take_eq_take_ofFn j.isLt.le (fun i => H i ω)
    rw [this]; exact h4
  have hindZ : iIndepFun (fun i : Fin j => H (e i)) P :=
    hindep.precomp (Fin.castLE_injective _)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 d)) (fun h : ℕ => H j ⁻¹' {(h : ℕ∞)}) := by
    intro x _ y _ hxy
    rw [Function.onFun, Set.disjoint_left]
    intro ω hx hy
    have hx : H j ω = (x : ℕ∞) := hx
    have hy : H j ω = (y : ℕ∞) := hy
    exact hxy (Nat.cast_injective (hx.symm.trans hy))
  have hsum : ∑ h ∈ Finset.Icc 1 d, (2 : ℝ≥0∞)⁻¹ ^ h ≤ 1 := by
    calc ∑ h ∈ Finset.Icc 1 d, (2 : ℝ≥0∞)⁻¹ ^ h
        = ∑ h ∈ Finset.Icc 1 d, P (H j ⁻¹' {(h : ℕ∞)}) := by
          apply Finset.sum_congr rfl
          intro h hh
          rw [Finset.mem_Icc] at hh
          exact (hmass j h hh.1 hh.2).symm
      _ = P (⋃ h ∈ Finset.Icc 1 d, H j ⁻¹' {(h : ℕ∞)}) :=
          (measure_biUnion_finset hdisj (fun h _ => hmeas j (measurableSet_singleton _))).symm
      _ ≤ 1 := prob_le_one
  calc P (Ev b d H j)
      ≤ P (⋃ h ∈ Finset.Icc 1 d, (H j ⁻¹' {(h : ℕ∞)} ∩ Z ⁻¹' A h)) := measure_mono hsub
    _ ≤ ∑ h ∈ Finset.Icc 1 d, P (H j ⁻¹' {(h : ℕ∞)} ∩ Z ⁻¹' A h) := measure_biUnion_finset_le _ _
    _ = ∑ h ∈ Finset.Icc 1 d, P (H j ⁻¹' {(h : ℕ∞)}) * P (Z ⁻¹' A h) := by
          apply Finset.sum_congr rfl
          intro h _
          exact indep_mul (H j) Z hXZ _ _
    _ ≤ ∑ h ∈ Finset.Icc 1 d, (2 : ℝ≥0∞)⁻¹ ^ h * (2 : ℝ≥0∞)⁻¹ ^ (b - 1) := by
          apply Finset.sum_le_sum
          intro h hh
          rw [Finset.mem_Icc] at hh
          rw [show H j ⁻¹' {(h : ℕ∞)} = {ω | H j ω = (h : ℕ∞)} from rfl, hmass j h hh.1 hh.2]
          gcongr
          exact fev_bound P h hh.1 j (fun i => H (e i)) (fun i => hmeas _) hindZ
            (fun i g hg1 hg2 => hmass _ g hg1 (hg2.trans hh.2)) (b - 1)
    _ = (∑ h ∈ Finset.Icc 1 d, (2 : ℝ≥0∞)⁻¹ ^ h) * (2 : ℝ≥0∞)⁻¹ ^ (b - 1) :=
          (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (2 : ℝ≥0∞)⁻¹ ^ (b - 1) := by gcongr
    _ = (2 : ℝ≥0∞)⁻¹ ^ (b - 1) := one_mul _

end Lemma34Aux

open Lemma34Aux in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d b N : ℕ) (hb : 1 ≤ b) (H : Fin N → Ω → ℕ∞)
    (hmeas : ∀ i, Measurable (H i))
    (hindep : iIndepFun H P)
    (hident : ∀ i j, IdentDistrib (H i) (H j) P P)
    (hmass : ∀ i, ∀ h : ℕ, 1 ≤ h → h ≤ d → P {ω | H i ω = (h : ℕ∞)} = (2 : ℝ≥0∞)⁻¹ ^ h) :
    P {ω | ¬ IsHyporulerENat b d (List.ofFn fun i => H i ω)} ≤
      (N : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ d + (2 : ℝ≥0∞)⁻¹ ^ (b - 1)) := by
  -- identical distribution is not needed: the masses `hmass` are given for every coordinate
  have _hident' := hident
  clear _hident' hident
  let S : Fin N → Set Ω := fun j => {ω | ∃ g : ℕ, 1 ≤ g ∧ g ≤ d ∧ H j ω = (g : ℕ∞)}
  have hsub : {ω | ¬ IsHyporulerENat b d (List.ofFn fun i => H i ω)} ⊆
      (⋃ j, (S j)ᶜ) ∪ ⋃ j, Ev b d H j := by
    intro ω hω
    by_cases hall : ∀ j, ω ∈ S j
    · right
      choose n hn1 hn2 hn3 using hall
      set l : List ℕ := List.ofFn n with hl
      have hof : (List.ofFn fun i => H i ω) = l.map (fun a : ℕ => (a : ℕ∞)) := by
        rw [hl, List.map_ofFn]
        congr 1
        funext i
        exact hn3 i
      have hbad : ¬ IsHyporuler b d l := fun hh => hω ⟨l, hof, hh⟩
      have hlr : ∀ a ∈ l, 1 ≤ a ∧ a ≤ d := by
        intro a ha
        rw [hl, List.mem_ofFn] at ha
        obtain ⟨i, rfl⟩ := ha
        exact ⟨hn1 i, hn2 i⟩
      obtain ⟨pre, h, suf, hsplit, h1, h2, hF⟩ := bad_split b d hb l hlr hbad
      have hlen : l.length = N := by rw [hl, List.length_ofFn]
      have hj : pre.length < N := by rw [← hlen, hsplit]; simp
      refine Set.mem_iUnion.2 ⟨⟨pre.length, hj⟩, h, h1, h2, ?_, ?_⟩
      · rw [hn3]
        congr 1
        have : l[pre.length]'(by rw [hlen]; exact hj) = h := by
          simp only [hsplit, List.getElem_append_right le_rfl, Nat.sub_self,
            List.getElem_cons_zero]
        rw [← this]
        simp [hl]
      · rw [hof, ← List.map_take, hsplit]
        simp only [List.take_left', List.map_reverse] at hF ⊢
        exact hF
    · left
      push Not at hall
      obtain ⟨j, hj⟩ := hall
      exact Set.mem_iUnion.2 ⟨j, hj⟩
  have hS : ∀ j, P (S j)ᶜ = (2 : ℝ≥0∞)⁻¹ ^ d := by
    intro j
    have hms : MeasurableSet (S j) :=
      (hmeas j) (MeasurableSet.of_discrete (s := {a : ℕ∞ | ∃ g : ℕ, 1 ≤ g ∧ g ≤ d ∧ a = g}))
    have hm := mass_range P (H j) (hmeas j) d (hmass j) d le_rfl
    rw [prob_compl_eq_one_sub hms, ← hm, ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
  calc P {ω | ¬ IsHyporulerENat b d (List.ofFn fun i => H i ω)}
      ≤ P ((⋃ j, (S j)ᶜ) ∪ ⋃ j, Ev b d H j) := measure_mono hsub
    _ ≤ P (⋃ j, (S j)ᶜ) + P (⋃ j, Ev b d H j) := measure_union_le _ _
    _ ≤ (∑ j, P (S j)ᶜ) + ∑ j, P (Ev b d H j) :=
        add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _)
    _ ≤ (∑ _j : Fin N, (2 : ℝ≥0∞)⁻¹ ^ d) + ∑ _j : Fin N, (2 : ℝ≥0∞)⁻¹ ^ (b - 1) := by
        gcongr with j _ j _
        · exact (hS j).le
        · exact ev_bound P d b N H hmeas hindep hmass j
    _ = (N : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ d + (2 : ℝ≥0∞)⁻¹ ^ (b - 1)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
