-- Prove2me | solution 1 for PvsNP.prefix_verdict_iff_cover_radius_lt
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T00:48:06.165043+00:00
-- url     : https://prove2.me/submissions/58e208d4-64e5-4b71-b717-83d3ffbe29ef

import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Finset.Max
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace PvsNP.PrefixCoverRadius

abbrev Word (width : ℕ) := Fin width → Bool

/-- Agreement at every address before the cutoff. -/
def agrees {width : ℕ} (cutoff : ℕ) (a b : Word width) : Prop :=
  ∀ i : Fin width, i.val < cutoff → a i = b i

/-- Take the prefix from a and the remaining addresses from b. -/
def splice {width : ℕ} (cutoff : ℕ) (a b : Word width) : Word width :=
  fun i => if i.val < cutoff then a i else b i

/-- The number of differing bits before the cutoff. -/
def prefixDistance {width : ℕ} (cutoff : ℕ) (a b : Word width) : ℕ :=
  (Finset.univ.filter fun i : Fin width => i.val < cutoff ∧ a i ≠ b i).card

/-- Words which are prefix-consistent with at least one YES word. -/
noncomputable def extensions {width : ℕ} (yes : Finset (Word width)) (cutoff : ℕ) :
    Finset (Word width) := by
  classical
  exact Finset.univ.filter fun x => ∃ y ∈ yes, agrees cutoff y x

@[simp]
theorem mem_extensions {width : ℕ} (yes : Finset (Word width)) (cutoff : ℕ) (x : Word width) :
    x ∈ extensions yes cutoff ↔ ∃ y ∈ yes, agrees cutoff y x := by
  classical
  simp [extensions]

/-- The distance to a nonempty finite set is attained. -/
noncomputable def nearestDistance {width : ℕ} (candidates : Finset (Word width))
    (nonempty : candidates.Nonempty) (x : Word width) : ℕ :=
  let distances := candidates.image (hammingDist x)
  distances.min' (nonempty.image _)

theorem nearestDistance_le {width : ℕ} (candidates : Finset (Word width))
    (nonempty : candidates.Nonempty) (x c : Word width) (mem : c ∈ candidates) :
    nearestDistance candidates nonempty x ≤ hammingDist x c := by
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ mem)

theorem exists_nearestDistance {width : ℕ} (candidates : Finset (Word width))
    (nonempty : candidates.Nonempty) (x : Word width) :
    ∃ c ∈ candidates, hammingDist x c = nearestDistance candidates nonempty x :=
  Finset.mem_image.mp (Finset.min'_mem _ _)

theorem le_nearestDistance_iff {width : ℕ} (candidates : Finset (Word width))
    (nonempty : candidates.Nonempty) (x : Word width) (threshold : ℕ) :
    threshold ≤ nearestDistance candidates nonempty x ↔
      ∀ c ∈ candidates, threshold ≤ hammingDist x c := by
  constructor
  · intro near c mem
    exact near.trans (nearestDistance_le candidates nonempty x c mem)
  · intro all
    obtain ⟨c, mem, equal⟩ := exists_nearestDistance candidates nonempty x
    rw [← equal]
    exact all c mem

/-- Maximum over full completions of all eligible YES prefixes. -/
noncomputable def radius {width : ℕ} (yes candidates : Finset (Word width))
    (nonempty : candidates.Nonempty) (cutoff : ℕ) : ℕ :=
  (extensions yes cutoff).sup (nearestDistance candidates nonempty)

/-- The radius detects exactly whether a YES word and a far word share the prefix. -/
theorem has_prefix_conflict_iff {width : ℕ} (yes candidates : Finset (Word width))
    (nonempty : candidates.Nonempty) (cutoff threshold : ℕ) (positive : 0 < threshold) :
    threshold ≤ radius yes candidates nonempty cutoff ↔
      ∃ y ∈ yes, ∃ x : Word width, agrees cutoff y x ∧
        ∀ c ∈ candidates, threshold ≤ hammingDist x c := by
  rw [radius, Finset.le_sup_iff positive]
  constructor
  · rintro ⟨x, mem, near⟩
    obtain ⟨y, hY, same⟩ := (mem_extensions yes cutoff x).mp mem
    exact ⟨y, hY, x, same, (le_nearestDistance_iff candidates nonempty x threshold).mp near⟩
  · rintro ⟨y, hY, x, same, far⟩
    exact ⟨x, (mem_extensions yes cutoff x).mpr ⟨y, hY, same⟩,
      (le_nearestDistance_iff candidates nonempty x threshold).mpr far⟩

/-- With unrestricted processing, a verdict based on the prefix exists
exactly at the lengths where the covering radius is below the threshold. -/
theorem exists_prefix_decider_iff {width : ℕ} (yes candidates : Finset (Word width))
    (nonempty : candidates.Nonempty) (cutoff threshold : ℕ) (positive : 0 < threshold) :
    (∃ verdict : Word width → Bool,
      (∀ a b, agrees cutoff a b → verdict a = verdict b) ∧
      (∀ y ∈ yes, verdict y = true) ∧
      (∀ x : Word width, (∀ c ∈ candidates, threshold ≤ hammingDist x c) →
        verdict x = false)) ↔ radius yes candidates nonempty cutoff < threshold := by
  constructor
  · rintro ⟨verdict, prefixOnly, accepts, rejects⟩
    by_contra! larger
    obtain ⟨y, hY, x, same, far⟩ :=
      (has_prefix_conflict_iff yes candidates nonempty cutoff threshold positive).mp larger
    have contradiction := prefixOnly y x same
    rw [accepts y hY, rejects x far] at contradiction
    cases contradiction
  · intro covered
    classical
    refine ⟨fun x => decide (x ∈ extensions yes cutoff), ?_, ?_, ?_⟩
    · intro a b same
      have memIff : a ∈ extensions yes cutoff ↔ b ∈ extensions yes cutoff := by
        simp only [mem_extensions]
        constructor
        · rintro ⟨y, hY, hA⟩
          exact ⟨y, hY, fun i before => (hA i before).trans (same i before)⟩
        · rintro ⟨y, hY, hB⟩
          exact ⟨y, hY, fun i before => (hB i before).trans (same i before).symm⟩
      simp [memIff]
    · intro y hY
      exact decide_eq_true ((mem_extensions yes cutoff y).mpr ⟨y, hY, fun _ _ => rfl⟩)
    · intro x far
      apply decide_eq_false
      intro mem
      obtain ⟨y, hY, same⟩ := (mem_extensions yes cutoff x).mp mem
      have conflict := (has_prefix_conflict_iff yes candidates nonempty cutoff threshold
        positive).mpr ⟨y, hY, x, same, far⟩
      exact (Nat.not_lt_of_ge conflict) covered

end PvsNP.PrefixCoverRadius

theorem solution {width : ℕ}
    (yes candidates : Finset (Fin width → Bool)) (nonempty : candidates.Nonempty)
    (cutoff threshold : ℕ) (positive : 0 < threshold) :
    let agrees := fun a b : Fin width → Bool =>
      ∀ i : Fin width, i.val < cutoff → a i = b i
    let completions : Finset (Fin width → Bool) := by
      classical
      exact Finset.univ.filter fun x => ∃ y ∈ yes, agrees y x
    let distance := fun x : Fin width → Bool =>
      (candidates.image (hammingDist x)).min' (nonempty.image (hammingDist x))
    (∃ verdict : (Fin width → Bool) → Bool,
      (∀ a b, agrees a b → verdict a = verdict b) ∧
      (∀ y ∈ yes, verdict y = true) ∧
      (∀ x : Fin width → Bool, (∀ c ∈ candidates, threshold ≤ hammingDist x c) →
        verdict x = false)) ↔ completions.sup distance < threshold := by
  classical
  let spelledOut : Finset (Fin width → Bool) := by
    classical
    exact Finset.univ.filter fun x => ∃ y ∈ yes,
      ∀ i : Fin width, i.val < cutoff → y i = x i
  have sameCompletions : spelledOut = PvsNP.PrefixCoverRadius.extensions yes cutoff := by
    ext x
    rw [PvsNP.PrefixCoverRadius.mem_extensions]
    simp [spelledOut, PvsNP.PrefixCoverRadius.agrees]
  dsimp only
  rw [show spelledOut.sup (fun x =>
      (candidates.image (hammingDist x)).min' (nonempty.image (hammingDist x))) =
      PvsNP.PrefixCoverRadius.radius yes candidates nonempty cutoff by
    rw [sameCompletions]
    rfl]
  exact PvsNP.PrefixCoverRadius.exists_prefix_decider_iff yes candidates nonempty cutoff
    threshold positive
