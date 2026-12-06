-- Prove2me | solution 1 for PvsNP.radius_one_majority_uses_nearest_anchor_parity
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T19:19:01.618606+00:00
-- url     : https://prove2.me/submissions/a66b0ba8-defc-41b8-a7df-26e550d7b0b1

import Mathlib

set_option autoImplicit false
namespace PvsNP.NearestAnchorMajority

def majority (l c r : Bool) : Bool := (l && c) || (l && r) || (c && r)
def advance (row : ℤ → Bool) (x : ℤ) : Bool :=
  majority (row (x - 1)) (row x) (row (x + 1))
def run (initial : ℤ → Bool) : ℕ → ℤ → Bool
  | 0 => initial
  | t + 1 => advance (run initial t)

def anchor (initial : ℤ → Bool) (x : ℤ) : Prop :=
  initial (x - 1) = initial x ∨ initial (x + 1) = initial x

def phase (t : ℕ) (b : Bool) : Bool := if t % 2 = 0 then b else !b

theorem phase_flip (t : ℕ) (b : Bool) :
    phase t (!b) = !(phase t b) := by
  by_cases h : t % 2 = 0 <;> simp [phase, h]

theorem phase_step (t : ℕ) (b : Bool) :
    phase (t + 1) b = !(phase t b) := by
  by_cases h : t % 2 = 0
  · have hn : (t + 1) % 2 ≠ 0 := by omega
    simp [phase, h, hn]
  · have hp : (t + 1) % 2 = 0 := by omega
    simp [phase, h, hp]

theorem majority_left (c r : Bool) : majority c c r = c := by
  cases c <;> cases r <;> rfl
theorem majority_right (l c : Bool) : majority l c c = c := by
  cases l <;> cases c <;> rfl
theorem majority_flip (c : Bool) : majority (!c) c (!c) = !c := by
  cases c <;> rfl

theorem eq_flip_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem anchor_left {initial : ℤ → Bool} {x : ℤ}
    (h : initial (x-1) = initial x) : anchor initial (x-1) := by
  right
  rw [show x-1+1 = x by omega]
  exact h.symm

theorem anchor_right {initial : ℤ → Bool} {x : ℤ}
    (h : initial (x+1) = initial x) : anchor initial (x+1) := by
  left
  rw [show x+1-1 = x by omega]
  exact h.symm

theorem run_formula (initial : ℤ → Bool) (d : ℤ → ℕ)
    (zeros : ∀ x, d x = 0 ↔ anchor initial x)
    (lipschitz : ∀ x, d x ≤ d (x-1) + 1 ∧ d x ≤ d (x+1) + 1)
    (descent : ∀ x, 0 < d x → d (x-1) + 1 = d x ∨ d (x+1) + 1 = d x)
    (t : ℕ) (x : ℤ) : run initial t x = phase (min t (d x)) (initial x) := by
  induction t generalizing x with
  | zero => simp [run, phase]
  | succ t ih =>
    rw [run, advance, ih, ih, ih]
    by_cases dz : d x = 0
    · rcases (zeros x).mp dz with l | r
      · rw [dz, (zeros (x-1)).mpr (anchor_left l), l, majority_left]
        simp only [Nat.min_zero]
      · rw [dz, (zeros (x+1)).mpr (anchor_right r), r, majority_right]
        simp only [Nat.min_zero]
    · have outside : ¬ anchor initial x := fun h => dz ((zeros x).mpr h)
      have l : initial (x-1) = !(initial x) :=
        eq_flip_of_ne (fun h => outside (Or.inl h))
      have r : initial (x+1) = !(initial x) :=
        eq_flip_of_ne (fun h => outside (Or.inr h))
      have dl := (lipschitz x).1
      have dr := (lipschitz x).2
      by_cases advancing : t < d x
      · rw [min_eq_left (by omega : t ≤ d (x-1)),
          min_eq_left (by omega : t ≤ d (x+1)),
          min_eq_left (by omega : t ≤ d x),
          min_eq_left (by omega : t+1 ≤ d x), l, r,
          phase_flip, majority_flip, phase_step]
      · have center : d x ≤ t := by omega
        rw [min_eq_right center, min_eq_right (by omega : d x ≤ t+1)]
        rcases descent x (by omega) with near | near
        · rw [min_eq_right (by omega : d (x-1) ≤ t), l, phase_flip,
            ← phase_step, near, majority_left]
        · rw [min_eq_right (by omega : d (x+1) ≤ t), r, phase_flip,
            ← phase_step, near, majority_right]

def within (x y : ℤ) (n : ℕ) : Prop := -(n : ℤ) ≤ y-x ∧ y-x ≤ (n : ℤ)

theorem existsAnchorBound (initial : ℤ → Bool) (nonempty : ∃ y, anchor initial y)
    (x : ℤ) : ∃ n, ∃ y, anchor initial y ∧ within x y n := by
  obtain ⟨y, h⟩ := nonempty
  refine ⟨(y-x).natAbs, y, h, ?_⟩
  unfold within
  omega

noncomputable def distance (initial : ℤ → Bool) (nonempty : ∃ y, anchor initial y)
    (x : ℤ) : ℕ := by
  classical
  exact Nat.find (existsAnchorBound initial nonempty x)

theorem distance_spec (initial : ℤ → Bool) (nonempty : ∃ y, anchor initial y) (x : ℤ) :
    ∃ y, anchor initial y ∧ within x y (distance initial nonempty x) := by
  classical
  exact Nat.find_spec (existsAnchorBound initial nonempty x)

theorem distance_le (initial : ℤ → Bool) (nonempty : ∃ y, anchor initial y)
    (x y : ℤ) (n : ℕ) (a : anchor initial y) (h : within x y n) :
    distance initial nonempty x ≤ n := by
  classical
  exact Nat.find_min' (existsAnchorBound initial nonempty x) ⟨y, a, h⟩

theorem nearest_anchor_formula (initial : ℤ → Bool) (nonempty : ∃ y, anchor initial y)
    (t : ℕ) (x : ℤ) :
    run initial t x = phase (min t (distance initial nonempty x)) (initial x) := by
  let d := distance initial nonempty
  change run initial t x = phase (min t (d x)) (initial x)
  have lip : ∀ z, d z ≤ d (z-1) + 1 ∧ d z ≤ d (z+1) + 1 := by
    intro z
    obtain ⟨yl, al, hl⟩ := distance_spec initial nonempty (z-1)
    obtain ⟨yr, ar, hr⟩ := distance_spec initial nonempty (z+1)
    change within (z-1) yl (d (z-1)) at hl
    change within (z+1) yr (d (z+1)) at hr
    unfold within at hl hr
    exact ⟨distance_le initial nonempty z yl (d (z-1)+1) al (by unfold within; omega),
      distance_le initial nonempty z yr (d (z+1)+1) ar (by unfold within; omega)⟩
  apply run_formula initial d ?_ lip ?_
  · intro z
    constructor
    · intro h
      obtain ⟨y, a, hy⟩ := distance_spec initial nonempty z
      change within z y (d z) at hy
      rw [h] at hy
      unfold within at hy
      rw [show z = y by omega]
      exact a
    · intro a
      have le := distance_le initial nonempty z z 0 a (by unfold within; omega)
      exact Nat.eq_zero_of_le_zero le
  · intro z positive
    obtain ⟨y, a, hy⟩ := distance_spec initial nonempty z
    change within z y (d z) at hy
    unfold within at hy
    have ne : y ≠ z := by
      intro equal
      subst y
      have le := distance_le initial nonempty z z 0 a (by unfold within; omega)
      change d z ≤ 0 at le
      omega
    rcases lt_or_gt_of_ne ne with left | right
    · have h : within (z-1) y (d z - 1) := by unfold within; omega
      have le := distance_le initial nonempty (z-1) y (d z-1) a h
      change d (z-1) ≤ d z-1 at le
      exact Or.inl (by have lower := (lip z).1; omega)
    · have h : within (z+1) y (d z - 1) := by unfold within; omega
      have le := distance_le initial nonempty (z+1) y (d z-1) a h
      change d (z+1) ≤ d z-1 at le
      exact Or.inr (by have lower := (lip z).2; omega)

theorem unanchored_formula (initial : ℤ → Bool) (none : ∀ y, ¬ anchor initial y)
    (t : ℕ) (x : ℤ) : run initial t x = phase t (initial x) := by
  induction t generalizing x with
  | zero => simp [phase, run]
  | succ t ih =>
    have l : initial (x-1) = !(initial x) :=
      eq_flip_of_ne (fun h => none x (Or.inl h))
    have r : initial (x+1) = !(initial x) :=
      eq_flip_of_ne (fun h => none x (Or.inr h))
    rw [run, advance, ih, ih, ih, l, r, phase_flip, majority_flip, phase_step]


theorem run_iterate (initial : ℤ → Bool) (n : ℕ) :
    run initial n = (advance^[n]) initial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, ih, Function.iterate_succ_apply']

/-- The supplied radius is the distance to the closest equal-pair endpoint.
Only the parity of time clipped to that radius is needed at the target. -/
theorem nearest_certificate (initial : ℤ → Bool) (t : ℕ) (x : ℤ) (d : ℕ)
    (found : ∃ y, anchor initial y ∧ within x y d)
    (nearest : ∀ k < d, ¬ ∃ y, anchor initial y ∧ within x y k) :
    run initial t x = phase (min t d) (initial x) := by
  obtain ⟨y, a, hy⟩ := found
  let nonempty : ∃ y, anchor initial y := ⟨y, a⟩
  have upper := distance_le initial nonempty x y d a hy
  have lower : d ≤ distance initial nonempty x :=
    Nat.le_of_not_gt (fun h => nearest _ h (distance_spec initial nonempty x))
  simpa only [Nat.le_antisymm upper lower] using nearest_anchor_formula initial nonempty t x

end PvsNP.NearestAnchorMajority

theorem solution (initial : ℤ → Bool) (t : ℕ) (x : ℤ) :
    let step := fun (row : ℤ → Bool) (i : ℤ) =>
      let left := row (i - 1)
      let center := row i
      let right := row (i + 1)
      (left && center) || (left && right) || (center && right)
    let anchor := fun y : ℤ => initial (y - 1) = initial y ∨ initial (y + 1) = initial y
    let within := fun (y : ℤ) (radius : ℕ) => -(radius : ℤ) ≤ y - x ∧ y - x ≤ (radius : ℤ)
    let answer := ((step^[t]) initial) x
    ((∀ y, ¬ anchor y) → answer = if t % 2 = 0 then initial x else !initial x) ∧
    (∀ d : ℕ, (∃ y, anchor y ∧ within y d) →
      (∀ k < d, ¬ ∃ y, anchor y ∧ within y k) →
        answer = if (min t d) % 2 = 0 then initial x else !initial x) := by
  constructor
  · intro none
    change ((PvsNP.NearestAnchorMajority.advance^[t]) initial) x =
      PvsNP.NearestAnchorMajority.phase t (initial x)
    rw [← PvsNP.NearestAnchorMajority.run_iterate]
    exact PvsNP.NearestAnchorMajority.unanchored_formula initial none t x
  · intro d found nearest
    change ((PvsNP.NearestAnchorMajority.advance^[t]) initial) x =
      PvsNP.NearestAnchorMajority.phase (min t d) (initial x)
    rw [← PvsNP.NearestAnchorMajority.run_iterate]
    exact PvsNP.NearestAnchorMajority.nearest_certificate initial t x d found nearest
