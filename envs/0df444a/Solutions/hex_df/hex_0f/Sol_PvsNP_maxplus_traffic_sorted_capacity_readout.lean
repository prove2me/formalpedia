-- Prove2me | solution 1 for PvsNP.maxplus_traffic_sorted_capacity_readout
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T21:22:37.662889+00:00
-- url     : https://prove2.me/submissions/6728d644-d6d5-409c-9a8c-171c1cc0f8b0

import Mathlib

set_option autoImplicit false

namespace PvsNP.CapacityTrafficMacro

abbrev Height := ℤ → ℤ

def slope (h : Height) (i : ℤ) : ℤ := h i - h (i - 1)

def flux (capacity here right : ℤ) : ℤ := min here (capacity - right)

def cellStep (capacity left here right : ℤ) : ℤ :=
  here + flux capacity left here - flux capacity here right

/-- On binary states with unit capacity this is elementary cellular automaton 184. -/
theorem cellStep_unit (left here right : ℤ)
    (leftBinary : 0 ≤ left ∧ left ≤ 1) (hereBinary : 0 ≤ here ∧ here ≤ 1)
    (rightBinary : 0 ≤ right ∧ right ≤ 1) :
    cellStep 1 left here right = if here = 0 then left else right := by
  have hereChoices : here = 0 ∨ here = 1 := by omega
  obtain equal | equal := hereChoices
  · have outgoing : 0 ≤ 1 - right := by omega
    simp [equal, cellStep, flux, min_eq_left leftBinary.2, min_eq_left outgoing]
  · have incoming : 1 - 1 ≤ left := by omega
    have outgoing : 1 - right ≤ 1 := by omega
    simp only [equal, one_ne_zero, ↓reduceIte, cellStep, flux,
      min_eq_right incoming, min_eq_right outgoing]
    omega

def heightStep (capacity : ℤ) (h : Height) (i : ℤ) : ℤ :=
  max (h (i - 1)) (h (i + 1) - capacity)

theorem heightStep_eq_sub_flux (capacity : ℤ) (h : Height) (i : ℤ) :
    heightStep capacity h i = h i - flux capacity (slope h i) (slope h (i + 1)) := by
  have succ_sub : i + 1 - 1 = i := by omega
  simp only [heightStep, flux, slope, succ_sub, min_def, max_def]
  split <;> split <;> omega

theorem slope_heightStep (capacity : ℤ) (h : Height) (i : ℤ) :
    slope (heightStep capacity h) i =
      cellStep capacity (slope h (i - 1)) (slope h i) (slope h (i + 1)) := by
  have pred_add : i - 1 + 1 = i := by omega
  simp only [slope, heightStep_eq_sub_flux, pred_add]
  unfold cellStep
  omega

theorem slope_heightStep_range (capacity M : ℤ) (h : Height)
    (bounded : ∀ i, 0 ≤ slope h i ∧ slope h i ≤ M) (i : ℤ) :
    0 ≤ slope (heightStep capacity h) i ∧ slope (heightStep capacity h) i ≤ M := by
  have pred_add : i - 1 + 1 = i := by omega
  have succ_sub : i + 1 - 1 = i := by omega
  have leftBound := bounded (i - 1)
  have rightBound := bounded (i + 1)
  simp only [slope, heightStep, pred_add, succ_sub, max_def] at *
  split <;> split <;> omega

/-- The schedule is written newest step first. -/
def heightRun (h : Height) : List ℤ → Height
  | [] => h
  | c :: cs => heightStep c (heightRun h cs)

def cellRun (x : ℤ → ℤ) : List ℤ → ℤ → ℤ
  | [] => x
  | c :: cs => fun i =>
      let row := cellRun x cs
      cellStep c (row (i - 1)) (row i) (row (i + 1))

theorem cellRun_eq_slope (h : Height) (cs : List ℤ) (i : ℤ) :
    cellRun (slope h) cs i = slope (heightRun h cs) i := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih => simp only [cellRun, heightRun, ih, slope_heightStep]

theorem heightRun_range (M : ℤ) (h : Height)
    (bounded : ∀ i, 0 ≤ slope h i ∧ slope h i ≤ M) (cs : List ℤ) (i : ℤ) :
    0 ≤ slope (heightRun h cs) i ∧ slope (heightRun h cs) i ≤ M := by
  induction cs generalizing i with
  | nil => exact bounded i
  | cons c cs ih => exact slope_heightStep_range c M (heightRun h cs) ih i

def score (h : Height) (i : ℤ) (length : ℕ) (selected : List ℤ) : ℤ :=
  h (i + 2 * (selected.length : ℤ) - (length : ℤ)) - selected.sum

theorem score_skip (h : Height) (i c : ℤ) (cs selected : List ℤ) :
    score h i (c :: cs).length selected = score h (i - 1) cs.length selected := by
  unfold score
  simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
  congr 2
  omega

theorem score_take (h : Height) (i c : ℤ) (cs selected : List ℤ) :
    score h i (c :: cs).length (c :: selected) =
      score h (i + 1) cs.length selected - c := by
  unfold score
  simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons]
  have address :
      i + 2 * ((selected.length : ℤ) + 1) - ((cs.length : ℤ) + 1) =
        i + 1 + 2 * (selected.length : ℤ) - (cs.length : ℤ) := by omega
  rw [address]
  omega

/-- Every choice of rightward steps gives a lower bound on the output height. -/
theorem score_le_heightRun (h : Height) (cs selected : List ℤ)
    (chosen : selected.Sublist cs) (i : ℤ) :
    score h i cs.length selected ≤ heightRun h cs i := by
  induction chosen generalizing i with
  | slnil => simp [score, heightRun]
  | cons c _ ih =>
    rw [score_skip, heightRun, heightStep]
    exact (ih _).trans (le_max_left _ _)
  | cons_cons c _ ih =>
    rw [score_take, heightRun, heightStep]
    exact (sub_le_sub_right (ih _) _).trans (le_max_right _ _)

/-- At least one path attains the output height. -/
theorem exists_score_eq_heightRun (h : Height) (cs : List ℤ) (i : ℤ) :
    ∃ selected : List ℤ, selected.Sublist cs ∧ score h i cs.length selected = heightRun h cs i := by
  induction cs generalizing i with
  | nil => exact ⟨[], .slnil, by simp [score, heightRun]⟩
  | cons c cs ih =>
    rw [heightRun, heightStep, max_def]
    split
    · obtain ⟨selected, chosen, equal⟩ := ih (i + 1)
      exact ⟨c :: selected, chosen.cons_cons c, by rw [score_take, equal]⟩
    · obtain ⟨selected, chosen, equal⟩ := ih (i - 1)
      exact ⟨selected, chosen.cons c, by rw [score_skip, equal]⟩

/-- Swapping adjacent times preserves the height on every site. -/
theorem heightStep_comm (a b : ℤ) (h : Height) (i : ℤ) :
    heightStep a (heightStep b h) i = heightStep b (heightStep a h) i := by
  have pred_add : i - 1 + 1 = i := by omega
  have succ_sub : i + 1 - 1 = i := by omega
  have charge : h (i + 1 + 1) - b - a = h (i + 1 + 1) - a - b := by omega
  simp only [heightStep, ← max_sub_sub_right, pred_add, succ_sub, charge,
    max_left_comm, max_comm]

theorem heightRun_of_perm (h : Height) {cs ds : List ℤ} (rearranged : cs.Perm ds)
    (i : ℤ) : heightRun h cs i = heightRun h ds i := by
  induction rearranged generalizing i with
  | nil => rfl
  | cons c _ ih => simp only [heightRun, heightStep, ih]
  | swap a b cs => exact heightStep_comm b a (heightRun h cs) i
  | trans _ _ ih₁ ih₂ => exact (ih₁ i).trans (ih₂ i)

theorem sum_take_le_sublist {sorted selected : List ℤ} (chosen : selected.Sublist sorted)
    (ordered : sorted.Pairwise (· ≤ ·)) :
    (sorted.take selected.length).sum ≤ selected.sum := by
  induction chosen with
  | slnil => simp
  | @cons selected remaining c chosen ih =>
    have order := List.pairwise_cons.mp ordered
    have smaller := ih order.2
    cases selected with
    | nil => simp
    | cons a selected =>
      have inRange : selected.length < remaining.length := by
        have fits := chosen.length_le
        simp only [List.length_cons] at fits
        omega
      rw [List.length_cons, List.take_succ_cons, List.sum_cons] at ⊢
      rw [List.length_cons, List.take_succ_eq_append_getElem inRange,
        List.sum_append, List.sum_singleton] at smaller
      have cheapest := order.1 _ (List.getElem_mem inRange)
      omega
  | cons_cons c _ ih =>
    simp only [List.length_cons, List.take_succ_cons, List.sum_cons]
    have smaller := ih (List.pairwise_cons.mp ordered).2
    omega

def sortedScore (h : Height) (cs : List ℤ) (i : ℤ) (r : ℕ) : ℤ :=
  h (i + 2 * (r : ℤ) - (cs.length : ℤ)) -
    ((cs.mergeSort (· ≤ ·)).take r).sum

/-- The cheapest choice at each displacement is the ordered prefix of capacities. -/
theorem sortedScore_le_heightRun (h : Height) (cs : List ℤ) (i : ℤ) (r : ℕ)
    (fits : r ≤ cs.length) : sortedScore h cs i r ≤ heightRun h cs i := by
  let ordered := cs.mergeSort (· ≤ ·)
  have permuted : ordered.Perm cs := List.mergeSort_perm _ _
  have count : (ordered.take r).length = r := by
    rw [List.length_take, permuted.length_eq, min_eq_left fits]
  have bound := score_le_heightRun h ordered (ordered.take r) (List.take_sublist _ _) i
  unfold score at bound
  rw [count, permuted.length_eq, heightRun_of_perm h permuted] at bound
  exact bound

/-- The sorted-prefix formula attains the output height in the admitted range. -/
theorem exists_sortedScore_eq_heightRun (h : Height) (cs : List ℤ) (i : ℤ) :
    ∃ r ≤ cs.length, sortedScore h cs i r = heightRun h cs i := by
  let ordered := cs.mergeSort (· ≤ ·)
  have permuted : ordered.Perm cs := List.mergeSort_perm _ _
  have increasing : ordered.Pairwise (· ≤ ·) :=
    List.sortedLE_iff_pairwise.mp List.sortedLE_mergeSort
  obtain ⟨selected, chosen, equal⟩ := exists_score_eq_heightRun h ordered i
  have fits := chosen.length_le
  rw [permuted.length_eq] at fits
  refine ⟨selected.length, fits, le_antisymm (sortedScore_le_heightRun h cs i _ fits) ?_⟩
  rw [← heightRun_of_perm h permuted, ← equal]
  have cheaper := sum_take_le_sublist chosen increasing
  simpa only [score, sortedScore, permuted.length_eq] using
    sub_le_sub_left cheaper (h (i + 2 * (selected.length : ℤ) - (cs.length : ℤ)))

end PvsNP.CapacityTrafficMacro

theorem solution (initial : ℤ → ℤ) (capacity : List ℤ) (i : ℤ) :
    let height := capacity.foldr
      (fun c (h : ℤ → ℤ) j => max (h (j-1)) (h (j+1)-c)) initial
    let score := fun r : ℕ =>
      initial (i + 2 * (r : ℤ) - (capacity.length : ℤ)) -
        ((capacity.mergeSort (· ≤ ·)).take r).sum
    (∀ r ≤ capacity.length, score r ≤ height i) ∧
    (∃ r ≤ capacity.length, score r = height i) := by
  have fold_height (cs : List ℤ) :
      cs.foldr (fun c (h : ℤ → ℤ) j => max (h (j-1)) (h (j+1)-c)) initial =
        PvsNP.CapacityTrafficMacro.heightRun initial cs := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [List.foldr_cons, ih]
      rfl
  dsimp only
  rw [fold_height capacity]
  exact ⟨PvsNP.CapacityTrafficMacro.sortedScore_le_heightRun initial capacity i,
    PvsNP.CapacityTrafficMacro.exists_sortedScore_eq_heightRun initial capacity i⟩
