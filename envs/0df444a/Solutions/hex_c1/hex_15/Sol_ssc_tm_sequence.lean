-- Prove2me | solution 1 for ssc_tm_sequence
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:05.903462+00:00
-- url     : https://prove2.me/submissions/1eb435af-c648-467b-8d8e-18ff0bce3e29

import Definitions.hex_e3.hex_21.Def_SscPost
private theorem extendSegment {q : ℕ} {M : Ssc.Machine q} {lo hi : ℤ} {t u : ℕ}
    {x y z : Ssc.Cfg q × ℤ} (first : Ssc.Segment M lo hi x t y) (second : Ssc.Segment M lo hi y u z) :
    Ssc.Segment M lo hi x (t+u) z := by
  induction first with
  | stop _ _ => simpa using second
  | cons bounds step tail ih => simpa [Nat.succ_add] using Ssc.Segment.cons bounds step (ih second)

private theorem liftFirst {q r : ℕ} (M : Ssc.Machine q) (N : Ssc.Machine r)
    {z w : Ssc.Cfg q × ℤ} (h : Ssc.advance M z = some w) :
    Ssc.advance (Ssc.sequenceTM M N) (Ssc.liftPos (Ssc.firstLabel r) z) =
      some (Ssc.liftPos (Ssc.firstLabel r) w) := by
  rcases z with ⟨⟨i,T⟩,p⟩
  cases action : M i T.head with
  | none => simp [Ssc.advance, Turing.TM0.step, action] at h
  | some action' =>
    obtain ⟨j,ins⟩ := action'
    cases ins <;> simp [Ssc.advance, Turing.TM0.step, action, Ssc.displacement] at h <;>
      subst w <;> simp [Ssc.advance, Turing.TM0.step, Ssc.liftPos, Ssc.displacement, action]
    case move d => cases d <;> rfl

private theorem liftSecond {q r : ℕ} (M : Ssc.Machine q) (N : Ssc.Machine r) (z : Ssc.Cfg r × ℤ) :
    Ssc.advance (Ssc.sequenceTM M N) (Ssc.liftPos (Ssc.secondLabel q) z) =
      (Ssc.advance N z).map (Ssc.liftPos (Ssc.secondLabel q)) := by
  rcases z with ⟨⟨i,T⟩,p⟩
  cases action : N i T.head with
  | none => simp [Ssc.advance, Turing.TM0.step, Ssc.liftPos, action]
  | some action' =>
    obtain ⟨j,ins⟩ := action'
    cases ins <;> simp [Ssc.advance, Turing.TM0.step, Ssc.liftPos, Ssc.displacement, action]
    case move d => cases d <;> rfl

private theorem transport {q r : ℕ} {M : Ssc.Machine q} {N : Ssc.Machine r}
    (labels : Fin (q+1) → Fin (r+1)) {lo hi : ℤ} {t : ℕ} {z w : Ssc.Cfg q × ℤ}
    (h : ∀ {a b}, Ssc.advance M a = some b →
      Ssc.advance N (Ssc.liftPos labels a) = some (Ssc.liftPos labels b))
    (run : Ssc.Segment M lo hi z t w) :
    Ssc.Segment N lo hi (Ssc.liftPos labels z) t (Ssc.liftPos labels w) := by
  induction run with
  | stop z b => exact .stop _ b
  | cons bounds step _ tail => exact .cons bounds (h step) tail

theorem solution {q r t u : ℕ} (M : Ssc.Machine q) (N : Ssc.Machine r)
    {lo hi pos : ℤ} {start : Ssc.Cfg q × ℤ} {c : Ssc.Cfg q} {w : Ssc.Cfg r × ℤ}
    (first : Ssc.Segment M lo hi start t (c,pos)) (halt : Turing.TM0.step M c = none)
    (second : Ssc.Segment N lo hi (⟨0,c.Tape⟩,pos) u w) :
    Ssc.Segment (Ssc.sequenceTM M N) lo hi (Ssc.liftPos (Ssc.firstLabel r) start)
      (t+1+u) (Ssc.liftPos (Ssc.secondLabel q) w) ∧
    (Turing.TM0.step N w.1 = none →
      Turing.TM0.step (Ssc.sequenceTM M N) (Ssc.liftPos (Ssc.secondLabel q) w).1 = none) := by
  have a := transport (Ssc.firstLabel r) (liftFirst M N) first
  have b := transport (Ssc.secondLabel q) (fun {z w} hz => by rw [liftSecond M N, hz]; rfl) second
  have bounds : lo ≤ pos ∧ pos ≤ hi := by cases second <;> assumption
  have finished : M c.q c.Tape.head = none := by
    cases c with
    | mk i T => cases act : M i T.head <;> simp_all [Turing.TM0.step]
  have step : Ssc.advance (Ssc.sequenceTM M N) (Ssc.liftPos (Ssc.firstLabel r) (c,pos)) =
      some (Ssc.liftPos (Ssc.secondLabel q) (⟨0,c.Tape⟩,pos)) := by
    simp [Ssc.advance, Ssc.liftPos, Turing.TM0.step, Ssc.displacement, finished]
  refine ⟨?_,?_⟩
  · simpa [Nat.add_assoc, Nat.add_comm 1 u] using extendSegment a (Ssc.Segment.cons bounds step b)
  · rcases w with ⟨⟨i,T⟩,p⟩
    cases act : N i T.head <;> simp [Ssc.liftPos, Turing.TM0.step, act]
