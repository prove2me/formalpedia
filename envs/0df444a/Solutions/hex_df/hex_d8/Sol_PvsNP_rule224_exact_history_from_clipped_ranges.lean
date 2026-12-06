-- Prove2me | solution 1 for PvsNP.rule224_exact_history_from_clipped_ranges
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T21:44:27.674832+00:00
-- url     : https://prove2.me/submissions/66901395-b214-4cbc-8265-bd506c2def0f

import Mathlib

set_option autoImplicit false

namespace PvsNP.MonotoneRule224

/-- Starting at the named site, visit n+1 occupied sites using forward jumps of size 1 or 2. -/
def HasPath (row : ℤ → Prop) : ℕ → ℤ → Prop
  | 0, i => row i
  | n+1, i => row i ∧ (HasPath row n (i+1) ∨ HasPath row n (i+2))

theorem path_start {row : ℤ → Prop} {n : ℕ} {i : ℤ} (p : HasPath row n i) :
    row i := by
  cases n with
  | zero => exact p
  | succ n => exact p.1

theorem path_prefix {row : ℤ → Prop} {n : ℕ} {i : ℤ} (p : HasPath row (n+1) i) :
    HasPath row n i := by
  induction n generalizing i with
  | zero => exact p.1
  | succ n ih => exact ⟨p.1, p.2.imp ih ih⟩

/-- Rule 224 expressed in a frame that shifts one site to the right per tick. -/
def movingRun (row : ℤ → Prop) : ℕ → ℤ → Prop
  | 0, i => row i
  | n+1, i => movingRun row n i ∧ (movingRun row n (i+1) ∨ movingRun row n (i+2))

theorem movingRun_iff_path (row : ℤ → Prop) (n : ℕ) (i : ℤ) :
    movingRun row n i ↔ HasPath row n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [movingRun, HasPath, ih, ih, ih]
    constructor
    · exact fun p => ⟨path_start p.1, p.2⟩
    · exact fun p => ⟨path_prefix p, p.2⟩

def run (row : ℤ → Prop) : ℕ → ℤ → Prop
  | 0, i => row i
  | n+1, i => run row n (i-1) ∧ (run row n i ∨ run row n (i+1))

theorem run_iff_movingRun (row : ℤ → Prop) (n : ℕ) (i : ℤ) :
    run row n i ↔ movingRun row n (i - (n : ℤ)) := by
  induction n generalizing i with
  | zero => simp [run, movingRun]
  | succ n ih =>
    rw [run, movingRun, ih, ih, ih]
    have left : i - 1 - (n : ℤ) = i - ((n+1 : ℕ) : ℤ) := by omega
    have center : i - (n : ℤ) = i - ((n+1 : ℕ) : ℤ) + 1 := by omega
    have right : i + 1 - (n : ℤ) = i - ((n+1 : ℕ) : ℤ) + 2 := by omega
    rw [left, center, right]

/-- The endpoint is occupied precisely when a path of seed ones starts at the shifted address. -/
theorem run_iff_path (row : ℤ → Prop) (n : ℕ) (i : ℤ) :
    run row n i ↔ HasPath row n (i - (n : ℤ)) :=
  (run_iff_movingRun row n i).trans (movingRun_iff_path row n _)

/-- A first forward jump of length one is always optimal when that next site is occupied. -/
theorem path_greedy_one {row : ℤ → Prop} (n : ℕ) (i : ℤ)
    (here : row i) (next : row (i+1)) :
    HasPath row (n+1) i ↔ HasPath row n (i+1) := by
  constructor
  · intro p
    rcases p.2 with one | two
    · exact one
    · cases n with
      | zero => exact next
      | succ n => exact ⟨next, Or.inl (by simpa only [show i+1+1 = i+2 by omega] using path_prefix two)⟩
  · intro p
    exact ⟨here, Or.inl p⟩

/-- If the next site is empty, a first jump of length two is the only option. -/
theorem path_greedy_two {row : ℤ → Prop} (n : ℕ) (i : ℤ)
    (here : row i) (empty : ¬ row (i+1)) :
    HasPath row (n+1) i ↔ HasPath row n (i+2) := by
  constructor
  · intro p
    exact p.2.resolve_left (fun one => empty (path_start one))
  · intro p
    exact ⟨here, Or.inr p⟩

end PvsNP.MonotoneRule224

namespace PvsNP.MonotoneRule224

/-- A sufficient whole-row certificate for all shifted Rule 224 readouts.
The supplied capacity can be the number of seed ones reachable to the
right by successive jumps of length at most two. -/
theorem run_iff_capacity
    (row : ℤ → Prop) (capacity : ℤ → ℕ)
    (occupied : ∀ i, row i ↔ 0 < capacity i)
    (afterOne : ∀ i, row i → row (i+1) → capacity i = capacity (i+1) + 1)
    (afterTwo : ∀ i, row i → ¬ row (i+1) → capacity i = capacity (i+2) + 1)
    (time : ℕ) (site : ℤ) :
    run row time site ↔ time < capacity (site - (time : ℤ)) := by
  rw [run_iff_path]
  have path (n : ℕ) (i : ℤ) : HasPath row n i ↔ n < capacity i := by
    classical
    induction n generalizing i with
    | zero => exact occupied i
    | succ n ih =>
      by_cases here : row i
      · by_cases next : row (i+1)
        · rw [path_greedy_one n i here next, ih, afterOne i here next]
          omega
        · rw [path_greedy_two n i here next, ih, afterTwo i here next]
          omega
      · have empty : capacity i = 0 := by
          by_contra! notZero
          exact here ((occupied i).mpr (Nat.pos_of_ne_zero notZero))
        rw [empty]
        exact ⟨fun found => (here (path_start found)).elim, fun impossible => (Nat.not_lt_zero _ impossible).elim⟩
  exact path time _

/-- Checking a piecewise expression for the capacity converts every future
cell query into fixed linear inequalities with binary time and site. -/
theorem run_iff_clipped_ranges
    (row : ℤ → Prop) (capacity : ℤ → ℕ) (ranges : List (ℤ × ℤ × ℤ))
    (occupied : ∀ i, row i ↔ 0 < capacity i)
    (afterOne : ∀ i, row i → row (i+1) → capacity i = capacity (i+1) + 1)
    (afterTwo : ∀ i, row i → ¬ row (i+1) → capacity i = capacity (i+2) + 1)
    (inside : ∀ i, row i ↔ ∃ v ∈ ranges, v.1 ≤ i ∧ i ≤ v.2.1)
    (affine : ∀ v ∈ ranges, ∀ i, v.1 ≤ i → i ≤ v.2.1 →
      (capacity i : ℤ) = v.2.2 - i + 1)
    (time : ℕ) (site : ℤ) :
    run row time site ↔ ∃ v ∈ ranges,
      v.1 ≤ site - (time : ℤ) ∧ site - (time : ℤ) ≤ v.2.1 ∧ site ≤ v.2.2 := by
  rw [run_iff_capacity row capacity occupied afterOne afterTwo]
  constructor
  · intro h
    have live : 0 < capacity (site - (time : ℤ)) := lt_of_le_of_lt (Nat.zero_le time) h
    obtain ⟨v, hv, lower, upper⟩ := (inside (site - (time : ℤ))).mp ((occupied _).mpr live)
    have fit := affine v hv _ lower upper
    exact ⟨v, hv, lower, upper, by omega⟩
  · rintro ⟨v, hv, lower, upper, cap⟩
    have fit := affine v hv _ lower upper
    omega


end PvsNP.MonotoneRule224

theorem solution (seed : ℤ → Prop) (state : ℕ → ℤ → Prop) (capacity : ℤ → ℕ)
    (ranges : List (ℤ × ℤ × ℤ))
    (initial : ∀ i, state 0 i ↔ seed i)
    (update : ∀ t i, state (t+1) i ↔ state t (i-1) ∧ (state t i ∨ state t (i+1)))
    (occupied : ∀ i, seed i ↔ 0 < capacity i)
    (afterOne : ∀ i, seed i → seed (i+1) → capacity i = capacity (i+1) + 1)
    (afterTwo : ∀ i, seed i → ¬ seed (i+1) → capacity i = capacity (i+2) + 1)
    (inside : ∀ i, seed i ↔ ∃ v ∈ ranges, v.1 ≤ i ∧ i ≤ v.2.1)
    (affine : ∀ v ∈ ranges, ∀ i, v.1 ≤ i → i ≤ v.2.1 →
      (capacity i : ℤ) = v.2.2 - i + 1)
    (t : ℕ) (i : ℤ) :
    state t i ↔ ∃ v ∈ ranges, v.1 ≤ i - (t : ℤ) ∧ i - (t : ℤ) ≤ v.2.1 ∧ i ≤ v.2.2 := by
  have genuine (time : ℕ) (site : ℤ) : state time site ↔ PvsNP.MonotoneRule224.run seed time site := by
    induction time generalizing site with
    | zero => exact initial site
    | succ time ih => rw [update, PvsNP.MonotoneRule224.run, ih (site-1), ih site, ih (site+1)]
  exact (genuine t i).trans
    (PvsNP.MonotoneRule224.run_iff_clipped_ranges seed capacity ranges
      occupied afterOne afterTwo inside affine t i)
