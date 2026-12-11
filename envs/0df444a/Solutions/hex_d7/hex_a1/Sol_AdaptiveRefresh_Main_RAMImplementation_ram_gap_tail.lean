-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_gap_tail
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:09:39.564258+00:00
-- url     : https://prove2.me/submissions/5f9e6a0a-2a4e-449a-abfb-44ae17e9e833

import Definitions.hex_3c.hex_ad.Def_AdaptiveRefresh_Main_RAMGapSampling
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace AdaptiveRefresh.Main.RAMImplementation.GapTail
private def booleanWords : ℕ → List (List Bool)
  | 0 => [[]]
  | k+1 => (booleanWords k).map (false :: ·) ++ (booleanWords k).map (true :: ·)

private theorem word_weight_false (a b : ℝ) (bs : List Bool) :
    a ^ (false :: bs).count false * b ^ (false :: bs).count true =
      a * (a ^ bs.count false * b ^ bs.count true) := by
  simp [List.count_cons, pow_succ]
  ring

private theorem word_weight_true (a b : ℝ) (bs : List Bool) :
    a ^ (true :: bs).count false * b ^ (true :: bs).count true =
      b * (a ^ bs.count false * b ^ bs.count true) := by
  simp [List.count_cons, pow_succ]
  ring

private theorem sum_booleanWords (length : ℕ) (a b : ℝ) :
    ((booleanWords length).map (fun bits => a ^ bits.count false * b ^ bits.count true)).sum =
      (a+b) ^ length := by
  induction length with
  | zero => simp [booleanWords]
  | succ length ih =>
    simp only [booleanWords, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      word_weight_false, word_weight_true]
    simp only [List.sum_map_mul_left, ih, pow_succ]
    ring

private theorem mem_booleanWords {bits : List Bool} {length : ℕ} :
    bits ∈ booleanWords length ↔ bits.length = length := by
  induction length generalizing bits with
  | zero => simp [booleanWords]
  | succ length ih =>
    cases bits with
    | nil => simp [booleanWords]
    | cons b bs => cases b <;> simp [booleanWords, List.mem_map, ih]

/-- Positions of the true entries of a given Boolean word. -/
def selectedBitPositions : List Bool → ℕ → List ℕ
  | [], _ => []
  | false :: bits, offset => selectedBitPositions bits (offset + 1)
  | true :: bits, offset => offset :: selectedBitPositions bits (offset + 1)

private theorem selectedBitPositions_length (bits : List Bool) (offset : ℕ) :
    (selectedBitPositions bits offset).length = bits.count true := by
  induction bits generalizing offset with
  | nil => simp [selectedBitPositions]
  | cons b bs ih => cases b <;> simp [selectedBitPositions, ih, Nat.add_comm]

private theorem select_initial_fails (bits : List Bool) (k offset : ℕ) :
    selectedBitPositions (List.replicate k false ++ bits) offset =
      selectedBitPositions bits (offset + k) := by
  induction k generalizing offset with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, selectedBitPositions, ih]
    congr 1
    omega

private theorem gapSelect_is_boolean_word (q : ℝ) (ω : ℕ → ℝ) (length draw offset : ℕ) :
    ∃ bits ∈ booleanWords length, gapSelect q ω draw offset length = selectedBitPositions bits offset := by
  induction length using Nat.strong_induction_on generalizing draw offset with
  | h length ih =>
    let g := geometricGap q (ω draw) length
    by_cases hg : g < length
    · let len := length - g - 1
      obtain ⟨bits, hbits, he⟩ := ih len (by dsimp [len]; omega) (draw+1) (offset+g+1)
      refine ⟨List.replicate g false ++ true :: bits, mem_booleanWords.mpr ?_, ?_⟩
      · rw [List.length_append, List.length_replicate, List.length_cons, mem_booleanWords.mp hbits]
        dsimp [len]
        omega
      · rw [select_initial_fails, selectedBitPositions, gapSelect]
        change (if g < length then (offset+g) :: gapSelect q ω (draw+1) (offset+g+1) len else []) = _
        rw [if_pos hg, he]
    · refine ⟨List.replicate length false, mem_booleanWords.mpr (by simp), ?_⟩
      have h := select_initial_fails [] length offset
      have hnil : selectedBitPositions (List.replicate length false) offset = [] := by
        simpa [selectedBitPositions] using h
      rw [hnil, gapSelect]
      exact if_neg hg

/-- The remaining length at a draw, and the number of skipped failures. A pair
of equal values is the final draw that finds no further success. -/
def bernoulliGapSchedule : List Bool → ℕ → List (ℕ × ℕ)
  | [], skipped => [(skipped, skipped)]
  | false :: bits, skipped => bernoulliGapSchedule bits (skipped + 1)
  | true :: bits, skipped => (skipped + 1 + bits.length, skipped) :: bernoulliGapSchedule bits 0

def gapWindow (q : ℝ) (spec : ℕ × ℕ) : Set ℝ :=
  if spec.2 < spec.1 then Set.Ico (q ^ (spec.2 + 1)) (q ^ spec.2)
  else Set.Ico 0 (q ^ spec.2)

def bernoulliGapEvent (q : ℝ) (schedule : List (ℕ × ℕ)) (start : ℕ) :
    Set (ℕ → ℝ) :=
  {ω | ∀ i : Fin schedule.length, ω (start + i.val) ∈ gapWindow q schedule[i]}

private noncomputable def gapMass (q : ℝ) (spec : ℕ × ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (q ^ spec.2 * if spec.2 < spec.1 then 1 - q else 1)

private theorem gapSchedule_mass (q : ℝ) (bits : List Bool) (skipped : ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    ((bernoulliGapSchedule bits skipped).map (gapMass q)).prod =
      ENNReal.ofReal (q ^ (skipped + bits.count false) * (1 - q) ^ bits.count true) := by
  induction bits generalizing skipped with
  | nil => simp [bernoulliGapSchedule, gapMass]
  | cons bit bits ih =>
    cases bit with
    | false =>
      simp [bernoulliGapSchedule, ih, Nat.add_left_comm, Nat.add_comm]
    | true =>
      have hlt : skipped < skipped + 1 + bits.length := by omega
      simp [bernoulliGapSchedule, ih, gapMass, hlt]
      rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hq.1 _) (sub_nonneg.mpr hq.2)),
        pow_add, pow_succ]
      congr 1
      ring

private theorem measurableSet_gapWindow (q : ℝ) (s : ℕ × ℕ) :
    MeasurableSet (gapWindow q s) := by
  unfold gapWindow
  split <;> exact measurableSet_Ico

private theorem gapWindow_sub_unit (q : ℝ) (s : ℕ × ℕ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    gapWindow q s ⊆ Set.Ico (0 : ℝ) 1 := by
  intro u hu
  unfold gapWindow at hu
  have hbound : q ^ s.2 ≤ 1 := pow_le_one₀ hq.1 hq.2
  split at hu
  · exact ⟨(pow_nonneg hq.1 _).trans hu.1, hu.2.trans_le hbound⟩
  · exact ⟨hu.1, hu.2.trans_le hbound⟩

private theorem measure_gapWindow (q : ℝ) (s : ℕ × ℕ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) (gapWindow q s) = gapMass q s := by
  rw [Measure.restrict_apply (measurableSet_gapWindow q s),
    Set.inter_eq_left.mpr (gapWindow_sub_unit q s hq)]
  by_cases h : s.2 < s.1
  · simp only [gapWindow, gapMass, if_pos h, Real.volume_Ico, pow_succ]
    congr 1
    ring
  · simp [gapWindow, gapMass, h, Real.volume_Ico]

private local instance : IsProbabilityMeasure
    ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num

private theorem measure_gapSchedule (q : ℝ) (schedule : List (ℕ × ℕ)) (start : ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    continuousTapeLaw (bernoulliGapEvent q schedule start) =
      (schedule.map (gapMass q)).prod := by
  let coord : Fin schedule.length ↪ ℕ :=
    ⟨fun i => start + i.val, by
      intro i j hij
      apply Fin.ext
      exact Nat.add_left_cancel hij⟩
  let coordinates := (Finset.univ : Finset (Fin schedule.length)).map coord
  let window (i : ℕ) := gapWindow q ((schedule[i-start]?).getD (0,0))
  have hcoord (i : Fin schedule.length) : window (coord i) = gapWindow q schedule[i] := by
    have he : coord i - start = i.val := by
      change start + i.val - start = i.val
      omega
    simp [window, he]
  have hs : bernoulliGapEvent q schedule start = Set.pi (↑coordinates : Set ℕ) window := by
    ext ω
    constructor
    · intro h i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (show i ∈ coordinates from hi)
      rw [hcoord]
      exact h j
    · intro h j
      change ω (coord j) ∈ gapWindow q schedule[j]
      rw [← hcoord]
      exact h (coord j) (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  rw [hs, continuousTapeLaw, Measure.infinitePi_pi _ (fun i _ => measurableSet_gapWindow q _)]
  unfold coordinates
  rw [Finset.prod_map, ← Fin.prod_univ_fun_getElem]
  refine Finset.prod_congr rfl fun i _ => ?_
  change ((volume : Measure ℝ).restrict (Set.Ico 0 1)) (window (coord i)) =
    gapMass q schedule[i]
  rw [hcoord, measure_gapWindow q _ hq]

/-- Every fixed pattern of selected and omitted positions has the exact
probability of independent sampling, despite one draw per gap. -/
theorem bernoulliGapEvent_mass (q : ℝ) (bits : List Bool) (start : ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    continuousTapeLaw (bernoulliGapEvent q (bernoulliGapSchedule bits 0) start) =
      ENNReal.ofReal (q ^ bits.count false * (1-q) ^ bits.count true) := by
  rw [measure_gapSchedule q _ start hq, gapSchedule_mass q bits 0 hq, Nat.zero_add]

private theorem pow_le_one_of_unit (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    q ^ i ≤ 1 := pow_le_one₀ hq.1 hq.2

private theorem pow_le_pow_of_index (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {i j : ℕ} (hij : i ≤ j) : q ^ j ≤ q ^ i := by
  rw [show j = i + (j - i) by omega, pow_add]
  simpa using mul_le_mul_of_nonneg_left (pow_le_one_of_unit q hq (j-i)) (pow_nonneg hq.1 i)

theorem geometricGap_eq_iff (q u : ℝ) (length j : ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (hj : j < length) :
    geometricGap q u length = j ↔ u ∈ Set.Ico (q ^ (j + 1)) (q ^ j) := by
  classical
  constructor
  · intro he
    unfold geometricGap at he
    split at he
    · rename_i h
      have hlower := (Nat.find_spec h).2
      rw [he] at hlower
      refine ⟨hlower, ?_⟩
      cases j with
      | zero => simpa using hu.2
      | succ j =>
        by_contra hge
        have hprev : j < length ∧ q ^ (j + 1) ≤ u := ⟨by omega, le_of_not_gt hge⟩
        have hmin := Nat.find_min' h hprev
        omega
    · omega
  · intro hu'
    have h : ∃ i, i < length ∧ q ^ (i + 1) ≤ u := ⟨j, hj, hu'.1⟩
    unfold geometricGap
    rw [dif_pos h]
    apply Nat.le_antisymm (Nat.find_min' h ⟨hj, hu'.1⟩)
    by_contra hlt
    have hpow := pow_le_pow_of_index q hq (show Nat.find h + 1 ≤ j by omega)
    exact (not_le_of_gt hu'.2) (hpow.trans (Nat.find_spec h).2)

theorem geometricGap_all_fail_iff (q u : ℝ) (length : ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : u < 1) :
    geometricGap q u length = length ↔ u < q ^ length := by
  classical
  constructor
  · intro he
    by_contra hn
    cases length with
    | zero =>
      exact hn (by simpa using hu)
    | succ length =>
      have hh : ∃ j, j < length + 1 ∧ q ^ (j + 1) ≤ u :=
        ⟨length, Nat.lt_succ_self _, le_of_not_gt hn⟩
      unfold geometricGap at he
      rw [dif_pos hh] at he
      have hlt := (Nat.find_spec hh).1
      omega
  · intro hu
    have hn : ¬ ∃ j, j < length ∧ q ^ (j + 1) ≤ u := by
      rintro ⟨j, hj, hju⟩
      exact (not_le_of_gt hu) ((pow_le_pow_of_index q hq (show j+1 ≤ length by omega)).trans hju)
    unfold geometricGap
    rw [dif_neg hn]

/-- On a uniform draw the gap result is the specified digit exactly on its
half-open interval. -/
theorem gapWindow_iff (q u : ℝ) (s : ℕ × ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Ico (0 : ℝ) 1) (hs : s.2 ≤ s.1) :
    u ∈ gapWindow q s ↔ geometricGap q u s.1 = s.2 := by
  unfold gapWindow
  rcases hs.lt_or_eq with hlt | heq
  · rw [if_pos hlt]
    exact (geometricGap_eq_iff q u _ _ hq hu hlt).symm
  · rw [if_neg (by omega), heq]
    exact ⟨fun h => (geometricGap_all_fail_iff q u _ hq hu.2).mpr h.2,
      fun h => ⟨hu.1, (geometricGap_all_fail_iff q u _ hq hu.2).mp h⟩⟩

private theorem first_true_decomp (bits : List Bool) :
    (∃ k, bits = List.replicate k false) ∨
      ∃ k rest, bits = List.replicate k false ++ true :: rest := by
  induction bits with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons bit bits ih =>
    cases bit with
    | true => exact Or.inr ⟨0, bits, rfl⟩
    | false =>
      rcases ih with ⟨k,rfl⟩ | ⟨k,rest,rfl⟩
      · exact Or.inl ⟨k+1,rfl⟩
      · exact Or.inr ⟨k+1,rest,rfl⟩

private theorem gapSchedule_initial_false (bits : List Bool) (k skipped : ℕ) :
    bernoulliGapSchedule (List.replicate k false ++ bits) skipped =
      bernoulliGapSchedule bits (skipped + k) := by
  induction k generalizing skipped with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, bernoulliGapSchedule, ih]
    congr 1
    omega

private theorem gapEvent_cons (q : ℝ) (s : ℕ × ℕ) (schedule : List (ℕ × ℕ))
    (ω : ℕ → ℝ) (start : ℕ) :
    ω ∈ bernoulliGapEvent q (s :: schedule) start ↔
      ω start ∈ gapWindow q s ∧ ω ∈ bernoulliGapEvent q schedule (start + 1) := by
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · simpa using h (⟨0, by simp⟩ : Fin (s :: schedule).length)
    · have hi : i.val + 1 < (s :: schedule).length := by simpa using Nat.succ_lt_succ i.isLt
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h ⟨i.val+1, hi⟩
  · rintro ⟨hs,h⟩ i
    cases hi : i.val with
    | zero => simpa [hi] using hs
    | succ j =>
      have hj : j < schedule.length := by
        have him := i.isLt
        simp only [List.length_cons, hi] at him
        omega
      simpa [hi, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h ⟨j,hj⟩

private theorem selectedBitPositions_initial_false (bits : List Bool) (k offset : ℕ) :
    selectedBitPositions (List.replicate k false ++ bits) offset =
      selectedBitPositions bits (offset + k) := by
  induction k generalizing offset with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, selectedBitPositions, ih]
    congr 1
    omega

/-- Reading successive exact gaps selects the prescribed positions precisely
on the finite product event for that Boolean word. -/
theorem gapSelect_eq_positions (q : ℝ) (ω : ℕ → ℝ) (bits : List Bool) (draw offset : ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hω : ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1) :
    gapSelect q ω draw offset bits.length = selectedBitPositions bits offset ↔
      ω ∈ bernoulliGapEvent q (bernoulliGapSchedule bits 0) draw := by
  induction hlen : bits.length using Nat.strong_induction_on generalizing bits draw offset with
  | h len ih =>
    rcases first_true_decomp bits with ⟨k,rfl⟩ | ⟨k,rest,rfl⟩
    · have hsch : bernoulliGapSchedule (List.replicate k false) 0 = [(k,k)] := by
        simpa [bernoulliGapSchedule] using gapSchedule_initial_false [] k 0
      have hpos : selectedBitPositions (List.replicate k false) offset = [] := by
        simpa [selectedBitPositions] using selectedBitPositions_initial_false [] k offset
      rw [← hlen, List.length_replicate, hsch, hpos, gapEvent_cons]
      have hnil : ω ∈ bernoulliGapEvent q [] (draw + 1) :=
        fun i => Fin.elim0 i
      rw [and_iff_left hnil, gapWindow_iff q _ _ hq (hω draw) (by simp)]
      rw [gapSelect]
      let g := geometricGap q (ω draw) k
      change (if g < k then (offset+g) :: gapSelect q ω (draw+1) (offset+g+1) (k-g-1)
        else []) = [] ↔ g = k
      have hg : g ≤ k := by
        unfold g geometricGap
        split
        · rename_i hex
          exact (Nat.find_spec hex).1.le
        · rfl
      by_cases he : g < k
      · rw [if_pos he]
        simp only [List.cons_ne_nil, false_iff]
        omega
      · rw [if_neg he]
        exact ⟨fun _ => by omega, fun _ => rfl⟩
    · let length := k + 1 + rest.length
      have hl : (List.replicate k false ++ true :: rest).length = length := by
        simp [length, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      have hk : k < length := by dsimp [length]; omega
      have hlt : rest.length < len := by rw [← hlen, hl]; dsimp [length]; omega
      have hrem : length - k - 1 = rest.length := by dsimp [length]; omega
      rw [← hlen, hl, gapSchedule_initial_false, Nat.zero_add, bernoulliGapSchedule, gapEvent_cons,
        selectedBitPositions_initial_false, selectedBitPositions]
      change gapSelect q ω draw offset length = (offset + k) :: selectedBitPositions rest (offset+k+1) ↔
        ω draw ∈ gapWindow q (length,k) ∧ ω ∈ bernoulliGapEvent q (bernoulliGapSchedule rest 0) (draw+1)
      rw [gapWindow_iff q _ _ hq (hω draw) hk.le, gapSelect]
      let g := geometricGap q (ω draw) length
      change (if g < length then (offset+g) :: gapSelect q ω (draw+1) (offset+g+1) (length-g-1) else []) =
          (offset+k) :: selectedBitPositions rest (offset+k+1) ↔
        g = k ∧ ω ∈ bernoulliGapEvent q (bernoulliGapSchedule rest 0) (draw+1)
      by_cases hg : g < length
      · rw [if_pos hg, List.cons.injEq]
        constructor
        · rintro ⟨hhead, htail⟩
          have he : g = k := Nat.add_left_cancel hhead
          refine ⟨he, (ih _ hlt rest (draw+1) (offset+k+1) rfl).mp ?_⟩
          simpa only [he, hrem] using htail
        · rintro ⟨he, htail⟩
          refine ⟨congrArg (offset + ·) he, ?_⟩
          have hv := (ih _ hlt rest (draw+1) (offset+k+1) rfl).mpr htail
          simpa only [he, hrem] using hv
      · rw [if_neg hg]
        constructor
        · intro h
          cases h
        · intro h
          exact (hg (by rwa [h.1])).elim



theorem continuousTapeLaw_ae_unit :
    ∀ᵐ ω ∂continuousTapeLaw, ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  have hf := measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure ℝ).restrict (Set.Ico 0 1)) i
  exact hf.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ico)

theorem gapSelect_mass (q : ℝ) (bits : List Bool) (start offset : ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    continuousTapeLaw {ω | gapSelect q ω start offset bits.length = selectedBitPositions bits offset} =
      ENNReal.ofReal (q ^ bits.count false * (1-q) ^ bits.count true) := by
  refine (measure_congr ?_).trans (bernoulliGapEvent_mass q bits start hq)
  filter_upwards [continuousTapeLaw_ae_unit] with ω hω
  exact propext (gapSelect_eq_positions q ω bits start offset hq hω)

end AdaptiveRefresh.Main.RAMImplementation.GapTail
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation AdaptiveRefresh.Main.RAMImplementation.GapTail
/-- A base-two Chernoff bound on the number of positions emitted by the skip
sampler. Only the probability law matters here, so the result applies at any
fixed starting coordinate of the tape. -/
theorem solution (q : ℝ) (length start offset threshold : ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    continuousTapeLaw {ω | threshold ≤ (gapSelect q ω start offset length).length} ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ threshold * (2-q) ^ length) := by
  classical
  let words := booleanWords length
  let W (i : Fin words.length) := words[i]
  let out (i : Fin words.length) := {ω | gapSelect q ω start offset length = selectedBitPositions (W i) offset}
  let bad (i : Fin words.length) := if threshold ≤ (W i).count true then out i else ∅
  have hcover : {ω | threshold ≤ (gapSelect q ω start offset length).length} ⊆ ⋃ i, bad i := by
    intro ω h
    obtain ⟨bs, hbs, hsel⟩ := gapSelect_is_boolean_word q ω length start offset
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hbs
    obtain ⟨hi', hget⟩ := List.getElem?_eq_some_iff.mp hi
    let j : Fin words.length := ⟨i,hi'⟩
    have he : W j = bs := hget
    change threshold ≤ (gapSelect q ω start offset length).length at h
    rw [hsel, selectedBitPositions_length] at h
    apply Set.mem_iUnion.mpr
    refine ⟨j, ?_⟩
    simp [bad, out, he, h, hsel]
  have hrest : 0 ≤ 1-q := sub_nonneg.mpr hq.2
  let a := (2 : ℝ)⁻¹ ^ threshold
  let weight (bs : List Bool) := q ^ bs.count false * (2*(1-q)) ^ bs.count true
  have hterm : ∀ i, continuousTapeLaw (bad i) ≤ ENNReal.ofReal (a * weight (W i)) := by
    intro i
    unfold bad
    split
    · rename_i hi
      have hl : (W i).length = length := mem_booleanWords.mp (List.getElem_mem i.isLt)
      have hm := gapSelect_mass q (W i) start offset hq
      rw [hl] at hm
      change continuousTapeLaw (out i) = _ at hm
      rw [hm]
      apply ENNReal.ofReal_le_ofReal
      have hpow : (2 : ℝ) ^ threshold ≤ 2 ^ (W i).count true :=
        pow_le_pow_right₀ (by norm_num) hi
      have htwo : 1 ≤ a * (2 : ℝ) ^ (W i).count true := by
        calc
          1 = a * (2 : ℝ) ^ threshold := by
            simp [a, ← mul_pow]
          _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
      have hqpow : 0 ≤ q ^ (W i).count false := pow_nonneg hq.1 _
      have hppow : 0 ≤ (1-q) ^ (W i).count true := pow_nonneg hrest _
      calc
        _ ≤ (a * (2 : ℝ) ^ (W i).count true) *
            (q ^ (W i).count false * (1-q) ^ (W i).count true) := by
          simpa using mul_le_mul_of_nonneg_right htwo (mul_nonneg hqpow hppow)
        _ = _ := by simp [weight, mul_pow]; ring
    · simp
  have hterms : ∀ i ∈ (Finset.univ : Finset (Fin words.length)), 0 ≤ a * weight (W i) :=
    fun i _ => mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg hq.1 _) (pow_nonneg (mul_nonneg (by norm_num) hrest) _))
  refine (measure_mono hcover).trans ((measure_iUnion_le bad).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (fun i _ => hterm i)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg hterms, ← Finset.mul_sum]
  have hsum : ∑ i : Fin words.length, weight (W i) = (q + 2*(1-q)) ^ length :=
    (Fin.sum_univ_fun_getElem words weight).trans (sum_booleanWords length q (2*(1-q)))
  rw [hsum, show q + 2*(1-q) = 2-q by ring]

