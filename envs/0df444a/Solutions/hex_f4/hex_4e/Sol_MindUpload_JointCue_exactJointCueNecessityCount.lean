-- Prove2me | solution 1 for MindUpload.JointCue.exactJointCueNecessityCount
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:05:18.057903+00:00
-- url     : https://prove2.me/submissions/305f22da-1f14-43e4-a2a0-a24457416423

import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Count


abbrev Outcome := Bool × Bool × Bool × Bool

def allowed (v : Outcome) : Bool :=
  let (o,a,b,c) := v
  (!o || a) && (!o || b) && (!a || c) && (!b || c)

def onlyBoth (v : Outcome) : Bool :=
  let (_,a,b,c) := v
  !a && !b && c

def baseCount (xs : List Outcome) : ℕ := xs.countP (fun v => v.1)
def cueACount (xs : List Outcome) : ℕ := xs.countP (fun v => v.2.1)
def cueBCount (xs : List Outcome) : ℕ := xs.countP (fun v => v.2.2.1)
def bothCount (xs : List Outcome) : ℕ := xs.countP (fun v => v.2.2.2)
def needBothCount (xs : List Outcome) : ℕ := xs.countP onlyBoth

theorem solution (N S A B C T : ℕ) :
    (∃ xs : List Outcome, xs.length = N ∧ (∀ v ∈ xs, allowed v = true) ∧
      baseCount xs = S ∧ cueACount xs = A ∧ cueBCount xs = B ∧
      bothCount xs = C ∧ needBothCount xs = T) ↔
    C ≤ N ∧ S+C ≤ A+B+T ∧ T+A ≤ C ∧ T+B ≤ C := by
  have key : ∀ xs : List Outcome, (∀ v ∈ xs, allowed v = true) →
      baseCount xs + bothCount xs ≤ cueACount xs + cueBCount xs + needBothCount xs ∧
      needBothCount xs + cueACount xs ≤ bothCount xs ∧
      needBothCount xs + cueBCount xs ≤ bothCount xs := by
    intro xs
    induction xs with
    | nil => intro _; simp [baseCount, cueACount, cueBCount, bothCount, needBothCount]
    | cons v l ih =>
      intro h
      have hv := h v (by simp)
      have hl := ih (fun w hw => h w (by simp [hw]))
      obtain ⟨o, a, b, c⟩ := v
      simp only [baseCount, cueACount, cueBCount, bothCount, needBothCount, List.countP_cons] at hl ⊢
      cases o <;> cases a <;> cases b <;> cases c <;> simp_all [allowed, onlyBoth] <;> omega
  constructor
  · rintro ⟨xs, hlen, hall, rfl, rfl, rfl, rfl, rfl⟩
    have := key xs hall
    refine ⟨?_, this.1, this.2.1, this.2.2⟩
    rw [← hlen]; exact List.countP_le_length
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨List.replicate S (true, true, true, true) ++
      List.replicate (A + B + T - C - S) (false, true, true, true) ++
      List.replicate (C - T - B) (false, true, false, true) ++
      List.replicate (C - T - A) (false, false, true, true) ++
      List.replicate T (false, false, false, true) ++
      List.replicate (N - C) (false, false, false, false), ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]; omega
    · intro v hv
      simp only [List.mem_append, List.mem_replicate] at hv
      rcases hv with ((((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> rfl
    · simp only [baseCount, cueACount, cueBCount, bothCount, needBothCount, onlyBoth,
        List.countP_append, List.countP_replicate]
      simp
      omega


