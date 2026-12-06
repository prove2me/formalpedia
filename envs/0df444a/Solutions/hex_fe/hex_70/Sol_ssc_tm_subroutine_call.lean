-- Prove2me | solution 1 for ssc_tm_subroutine_call
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:02.133438+00:00
-- url     : https://prove2.me/submissions/df5cadd5-a085-47f1-9ccd-c6d088db10b3

import Theorems.hex_3c.hex_79.Thm_ssc_tm_framed_segment
private theorem appendOne {q : ℕ} {M : Ssc.Machine q} {a b : ℤ} {t : ℕ} {x y z : Ssc.Cfg q × ℤ}
    (earlier : Ssc.Segment M a b x t y) (step : Ssc.advance M y=some z) (inside : a≤z.2 ∧ z.2≤b) :
    Ssc.Segment M a b x (t+1) z := by
  induction earlier with
  | stop y hy => exact .cons hy step (.stop _ inside)
  | cons hx action rest ih => exact .cons hx action (ih step)
  
private theorem segmentOfAfter {q : ℕ} (M : Ssc.Machine q) (word : List Ssc.Symbol) (t : ℕ)
    {lo hi : ℤ} {z : Ssc.Cfg q × ℤ} (run : Ssc.after M word t=some z)
    (bounded : ∀ j≤t, ∀ w : Ssc.Cfg q × ℤ, Ssc.after M word j=some w → lo≤w.2 ∧ w.2≤hi) :
    Ssc.Segment M lo hi (Turing.TM0.init word,0) t z := by
  induction t generalizing z with
  | zero =>
    obtain rfl : (Turing.TM0.init word,0)=z := Option.some.inj run
    exact .stop _ (bounded 0 le_rfl _ rfl)
  | succ t ih =>
    cases ht : Ssc.after M word t with
    | none => simp [Ssc.after,ht] at run
    | some w =>
      have action : Ssc.advance M w=some z := by
        rcases w with ⟨c,pos⟩
        cases hs : Turing.TM0.step M c <;> simpa [Ssc.after,Ssc.advance,ht,hs] using run
      exact appendOne (ih ht (fun j hj u => bounded j (by omega) u)) action (bounded _ le_rfl z run)

theorem solution {q : ℕ} (M : Ssc.Machine q) (word : List Ssc.Symbol) (answer : List Bool → Prop)
    (t space maxBits : ℕ) (run : Ssc.HaltsUsing M word answer t space)
    (lengthBound : ∀ bits, answer bits → bits.length≤maxBits) (base : ℤ) (start : Ssc.Cfg q × ℤ)
    (prepared : Ssc.SameInterval base (-(space:ℤ)) ((space:ℤ)+maxBits) (Turing.TM0.init word,0) start) :
    ∃ (finish : Ssc.Cfg q × ℤ) (bits : List Bool),
      Ssc.Segment M (-(space:ℤ)+base) (((space:ℤ)+maxBits)+base) start t finish ∧
      Turing.TM0.step M finish.1=none ∧ Ssc.outputAt finish.1 bits ∧ answer bits ∧
      (-(space:ℤ)+base≤finish.2 ∧ finish.2≤(space:ℤ)+base) ∧
      ∀ i : ℤ, (i < -(space : ℤ) + base ∨ (space : ℤ) + (maxBits : ℤ) + base < i) → Ssc.cell finish i=Ssc.cell start i := by
  obtain ⟨c,pos,lo,hi,bits,last,halt,out,ans,_,_,width,visited⟩ := run
  have zero := visited 0 (by omega) (Turing.TM0.init word) 0 rfl
  have lastPos := visited t le_rfl c pos last
  have lower : -(space:ℤ)≤lo := by omega
  have upper : hi≤(space:ℤ) := by omega
  have seg := segmentOfAfter M word t last (lo:= -(space:ℤ)) (hi:=(space:ℤ)+maxBits) (by
    intro j hj w hw
    have here := visited j hj w.1 w.2 hw
    omega)
  obtain ⟨finish,seg',rel,unchanged⟩ := ssc_tm_framed_segment M seg start prepared
  have posEq : finish.2=pos+base := rel.2.1
  have control : finish.1.q=c.q := rel.1
  have nbound := lengthBound bits ans
  have same (i : ℕ) (ib : i≤bits.length) : finish.1.Tape.nth i=c.Tape.nth i := by
    have eq := rel.2.2 (pos+i) (by omega) (by omega)
    change finish.1.Tape.nth (pos+i+base-finish.2)=c.Tape.nth (pos+i-pos) at eq
    simpa only [posEq,show pos+(i:ℤ)+base-(pos+base)=(i:ℤ) by omega,
      show pos+(i:ℤ)-pos=(i:ℤ) by omega] using eq
  have head : finish.1.Tape.head=c.Tape.head := by simpa [Turing.Tape.nth_zero] using same 0 (Nat.zero_le _)
  have noAction : M c.q c.Tape.head=none := by
    rcases c with ⟨k,T⟩
    cases act : M k T.head <;> simp_all [Turing.TM0.step]
  refine ⟨finish,bits,seg',?_,⟨?_,?_⟩,ans,by omega,unchanged⟩
  · simp [Turing.TM0.step,control,head,noAction]
  · intro i
    exact (same i.val i.isLt.le).trans (out.1 i)
  · exact (same bits.length le_rfl).trans out.2
