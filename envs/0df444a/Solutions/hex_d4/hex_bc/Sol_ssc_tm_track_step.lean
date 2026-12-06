-- Prove2me | solution 1 for ssc_tm_track_step
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:14.093511+00:00
-- url     : https://prove2.me/submissions/3980d68a-8367-450d-8a3d-b1d8fec475c8

import Definitions.hex_de.hex_08.Def_SscTrack
namespace TrackStepProof
private def applyInstruction {q : ℕ} (s : Fin (q+1)) (action : Turing.TM0.Stmt Ssc.Symbol) (z : Ssc.Cfg q × ℤ) : Ssc.Cfg q × ℤ :=
  match action with
  | .write b => (⟨s,z.1.Tape.write b⟩,z.2)
  | .move .left => (⟨s,z.1.Tape.move .left⟩,z.2-1)
  | .move .right => (⟨s,z.1.Tape.move .right⟩,z.2+1)

private theorem stepKnown {q : ℕ} (M : Ssc.Machine q) (z : Ssc.Cfg q × ℤ) (s : Fin (q+1))
    (action : Turing.TM0.Stmt Ssc.Symbol) (known : M z.1.q z.1.Tape.head=some (s,action)) :
    Ssc.advance M z=some (applyInstruction s action z) := by
  rcases z with ⟨⟨k,T⟩,pos⟩
  change M k T.head=_ at known
  cases action with
  | move d => cases d <;> simp [Ssc.advance,Turing.TM0.step,Ssc.displacement,known,applyInstruction,Int.sub_eq_add_neg]
  | write b => simp [Ssc.advance,Turing.TM0.step,Ssc.displacement,known,applyInstruction]

private theorem cellAction {q : ℕ} (s : Fin (q+1)) (a : Turing.TM0.Stmt Ssc.Symbol) (z : Ssc.Cfg q × ℤ) (i : ℤ) :
    Ssc.cell (applyInstruction s a z) i = match a with
      | .move _ => Ssc.cell z i
      | .write b => if i=z.2 then b else Ssc.cell z i := by
  cases a with
  | write b => simp [Ssc.cell,applyInstruction,Turing.Tape.write_nth,sub_eq_zero]
  | move d =>
    cases d <;> simp only [Ssc.cell,applyInstruction,Turing.Tape.move_left_nth,Turing.Tape.move_right_nth] <;> congr 1 <;> omega


private def intermediate {q : ℕ} (s : Fin (q+1)) : Turing.Dir → Fin (Ssc.trackStates q+1)
  | .left => Ssc.trackLeft s
  | .right => Ssc.trackRight s

private def done {q : ℕ} (s : Fin (q+1)) (a : Turing.TM0.Stmt Ssc.Symbol)
    (w : Ssc.Cfg (Ssc.trackStates q) × ℤ) : Ssc.Cfg (Ssc.trackStates q) × ℤ :=
  match a with
  | .write y => applyInstruction (Ssc.trackLive s) (.write y) w
  | .move d => applyInstruction (Ssc.trackLive s) (.move d) (applyInstruction (intermediate s d) (.move d) w)

private theorem agreement {q : ℕ} {base lo hi : ℤ} {x : Ssc.Cfg q × ℤ} {w : Ssc.Cfg (Ssc.trackStates q) × ℤ}
    (h : Ssc.OnTrack base lo hi x w) (s : Fin (q+1)) (a : Turing.TM0.Stmt Ssc.Symbol) :
    Ssc.OnTrack base lo hi (applyInstruction s a x) (done s a w) ∧
      ∀ i : ℤ, Ssc.cell (done s a w) (base+2*i+1)=Ssc.cell w (base+2*i+1) := by
  rcases h with ⟨_,pos,cells⟩
  cases a with
  | write y =>
    refine ⟨⟨rfl,pos,?_⟩,?_⟩
    · intro i ha hb
      simp only [done,cellAction]
      by_cases hit : i=x.2
      · simp [hit,pos]
      · simp [hit,show base+2*i≠w.2 by omega,cells i ha hb]
    · intro i
      simp only [done,cellAction,if_neg (show base+2*i+1≠w.2 by omega)]
  | move d =>
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · cases d <;> rfl
    · cases d <;> dsimp [done,applyInstruction] <;> omega
    · intro i ha hb
      simpa only [done,cellAction] using cells i ha hb
    · intro i
      simp only [done,cellAction]

private theorem withinHead {q : ℕ} {base lo hi : ℤ} {x : Ssc.Cfg q × ℤ} {w : Ssc.Cfg (Ssc.trackStates q) × ℤ}
    (h : Ssc.OnTrack base lo hi x w) (within : lo≤x.2 ∧ x.2≤hi) :
    w.1.Tape.head=x.1.Tape.head := by
  have same := h.2.2 x.2 within.1 within.2
  simpa only [Ssc.cell,h.2.1,sub_self,Turing.Tape.nth_zero] using same

end TrackStepProof

theorem solution {q : ℕ} (M : Ssc.Machine q) {base lo hi : ℤ}
    {x y : Ssc.Cfg q × ℤ} (w : Ssc.Cfg (Ssc.trackStates q) × ℤ) (rel : Ssc.OnTrack base lo hi x w)
    (within : lo≤x.2 ∧ x.2≤hi) (action : Ssc.advance M x=some y) (after : lo≤y.2 ∧ y.2≤hi) :
    ∃ (n : ℕ) (v : Ssc.Cfg (Ssc.trackStates q) × ℤ), 1≤n ∧ n≤2 ∧
      Ssc.Segment (Ssc.trackMachine M) (base+2*lo) (base+2*hi) w n v ∧ Ssc.OnTrack base lo hi y v ∧
      ∀ i : ℤ, Ssc.cell v (base+2*i+1)=Ssc.cell w (base+2*i+1) := by
  cases act : M x.1.q x.1.Tape.head with
  | none => simp [Ssc.advance,Turing.TM0.step,act] at action
  | some pair =>
    obtain ⟨s,a⟩ := pair
    have next := Option.some.inj ((TrackStepProof.stepKnown M x s a act).symm.trans action)
    subst y
    obtain ⟨nextRel,untouched⟩ := TrackStepProof.agreement rel s a
    have head := TrackStepProof.withinHead rel within
    have position := rel.2.1
    have bound : base+2*lo≤w.2 ∧ w.2≤base+2*hi := by omega
    cases a with
    | write b =>
      refine ⟨1,_,by decide,by decide,?_,nextRel,untouched⟩
      apply Ssc.Segment.cons bound (TrackStepProof.stepKnown _ _ _ (.write b) ?_) (.stop _ bound)
      simp [rel.1,head,act]
    | move d =>
      let mid := TrackStepProof.applyInstruction (TrackStepProof.intermediate s d) (.move d) w
      let finish := TrackStepProof.done s (.move d) w
      have boundMid : base+2*lo≤mid.2 ∧ mid.2≤base+2*hi := by
        cases d <;> dsimp [mid,TrackStepProof.applyInstruction] at * <;> omega
      have boundEnd : base+2*lo≤finish.2 ∧ finish.2≤base+2*hi := by
        have pos := nextRel.2.1
        change finish.2=_ at pos
        omega
      refine ⟨2,finish,by decide,by decide,?_,nextRel,untouched⟩
      apply Ssc.Segment.cons bound (TrackStepProof.stepKnown _ w _ (.move d) ?_)
      · apply Ssc.Segment.cons boundMid (TrackStepProof.stepKnown _ mid _ (.move d) ?_) (.stop _ boundEnd)
        cases d <;> simp [mid,TrackStepProof.intermediate,TrackStepProof.applyInstruction]
      · cases d <;> simp [rel.1,head,act,TrackStepProof.intermediate]
