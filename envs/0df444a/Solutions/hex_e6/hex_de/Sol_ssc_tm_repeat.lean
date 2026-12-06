-- Prove2me | solution 1 for ssc_tm_repeat
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:05.329523+00:00
-- url     : https://prove2.me/submissions/799ed895-f9de-463e-bb34-0ef7664a4644

import Definitions.hex_6c.hex_ff.Def_SscRepeat
import Mathlib.Algebra.BigOperators.Ring.Finset
private theorem appendRun {q : ℕ} {M : Ssc.Machine q} {lo hi : ℤ} {t u : ℕ}
    {x y z : Ssc.Cfg q × ℤ} (r : Ssc.Segment M lo hi x t y) (s : Ssc.Segment M lo hi y u z) :
    Ssc.Segment M lo hi x (t+u) z := by
  induction r with
  | stop _ _ => simpa using s
  | cons bounds step _ ih => simpa [Nat.succ_add] using Ssc.Segment.cons bounds step (ih s)

private theorem copyRun {q : ℕ} (M : Ssc.Machine q) (again : Fin (q+1) → Bool)
    {lo hi : ℤ} {t : ℕ} {x y : Ssc.Cfg q × ℤ} (run : Ssc.Segment M lo hi x t y) :
    Ssc.Segment (Ssc.repeatTM M again) lo hi x t y := by
  induction run with
  | stop _ bounds => exact .stop _ bounds
  | @cons x z t y bounds step _ tail =>
    apply Ssc.Segment.cons bounds _ tail
    rcases x with ⟨⟨s,T⟩,p⟩
    cases cmd : M s T.head with
    | none => simp [Ssc.advance,Turing.TM0.step,cmd] at step
    | some inst => simpa [Ssc.advance,Turing.TM0.step,Ssc.displacement,Ssc.repeatTM,cmd] using step

private theorem inactive {q : ℕ} {M : Ssc.Machine q} {c : Ssc.Cfg q} (h : Turing.TM0.step M c=none) :
    M c.q c.Tape.head=none := by
  cases c with
  | mk i T => cases action : M i T.head <;> simp_all [Turing.TM0.step]

private theorem initialBounds {q : ℕ} {M : Ssc.Machine q} {lo hi : ℤ} {t : ℕ}
    {x y : Ssc.Cfg q × ℤ} (run : Ssc.Segment M lo hi x t y) : lo≤x.2 ∧ x.2≤hi := by
  cases run <;> assumption

theorem solution {q : ℕ} (body : Ssc.Machine q) (again : Fin (q+1) → Bool) (n : ℕ) (lo hi : ℤ)
    (start finish : ℕ → Ssc.Cfg q × ℤ) (time : ℕ → ℕ)
    (run : ∀ i≤n, Ssc.Segment body lo hi (start i) (time i) (finish i))
    (halt : ∀ i≤n, Turing.TM0.step body (finish i).1=none)
    (control : ∀ i≤n, again (finish i).1.q=decide (i<n))
    (next : ∀ i<n, start (i+1)=Ssc.restart (finish i)) :
    Ssc.Segment (Ssc.repeatTM body again) lo hi (start 0)
      ((Finset.range (n+1)).sum time+n) (finish n) ∧
    Turing.TM0.step (Ssc.repeatTM body again) (finish n).1=none := by
  let loop := Ssc.repeatTM body again
  have bounds (i : ℕ) (hi' : i≤n) : lo≤(start i).2 ∧ (start i).2≤hi := initialBounds (run i hi')
  have prefixRun (k : ℕ) (hk : k≤n) :
      Ssc.Segment loop lo hi (start 0) ((Finset.range k).sum time+k) (start k) := by
    induction k with
    | zero => simpa using (Ssc.Segment.stop (M:=loop) (start 0) (bounds 0 (by omega)))
    | succ k ih =>
      have lt : k<n := by omega
      have done := inactive (halt k lt.le)
      have yes : again (finish k).1.q=true := by simp [control k lt.le,lt]
      have handoff : Ssc.advance loop (finish k)=some (start (k+1)) := by
        rw [next k lt]
        simp [loop,Ssc.advance,Turing.TM0.step,Ssc.repeatTM,Ssc.restart,Ssc.displacement,done,yes]
      have endBounds : lo≤(finish k).2 ∧ (finish k).2≤hi := by
        have b := bounds (k+1) hk
        simpa [next k lt,Ssc.restart] using b
      have switch : Ssc.Segment loop lo hi (finish k) 1 (start (k+1)) :=
        .cons endBounds handoff (.stop _ (bounds (k+1) hk))
      have full := appendRun (appendRun (ih lt.le) (copyRun body again (run k lt.le))) switch
      simpa [Finset.sum_range_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using full
  refine ⟨?_,?_⟩
  · have full := appendRun (prefixRun n le_rfl) (copyRun body again (run n le_rfl))
    simpa [Finset.sum_range_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using full
  · have done := inactive (halt n le_rfl)
    have stop : again (finish n).1.q=false := by simp [control]
    simp [Turing.TM0.step,Ssc.repeatTM,done,stop]
