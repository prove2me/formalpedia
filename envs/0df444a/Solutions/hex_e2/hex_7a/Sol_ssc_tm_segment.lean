-- Prove2me | solution 1 for ssc_tm_segment
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:05.808056+00:00
-- url     : https://prove2.me/submissions/66042aaa-12e5-4e15-8a3d-86a3168d682a

import Definitions.hex_e6.hex_0f.Def_SscTapes


theorem solution {q : ℕ} {M : Ssc.Machine q} {lo hi : ℤ}
    {z w : Ssc.Cfg q × ℤ} {t t₀ : ℕ} (input : List Ssc.Symbol)
    (start : Ssc.after M input t₀ = some z) (seg : Ssc.Segment M lo hi z t w) :
    Ssc.after M input (t₀+t) = some w ∧
    ∀ j, j ≤ t → ∀ u : Ssc.Cfg q × ℤ,
      Ssc.after M input (t₀+j) = some u → lo ≤ u.2 ∧ u.2 ≤ hi := by
  induction seg generalizing t₀ with
  | stop z h =>
    refine ⟨by simpa using start, ?_⟩
    intro j hj u hu
    obtain rfl : j = 0 := by omega
    have eq : z = u := Option.some.inj (start.symm.trans (by simpa using hu))
    simpa [← eq] using h
  | @cons z y w t bounds step tail ih =>
    have next : Ssc.after M input (t₀+1) = some y := by
      rcases z with ⟨c,p⟩
      cases hs : Turing.TM0.step M c <;> simpa [Ssc.after, start, Ssc.advance, hs] using step
    obtain ⟨endRun, visits⟩ := ih next
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 t] using endRun, ?_⟩
    intro j hj u hu
    cases j with
    | zero =>
      have eq : z = u := Option.some.inj (start.symm.trans (by simpa using hu))
      simpa [← eq] using bounds
    | succ j =>
      apply visits j (by omega) u
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hu
