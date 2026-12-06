-- Prove2me | solution 1 for ssc_tm_stack_subcall
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:21.395176+00:00
-- url     : https://prove2.me/submissions/e950e2df-7b08-4552-a2e7-2144b06a79e9

import Definitions.hex_26.hex_6d.Def_SscNativeCall
import Definitions.hex_cb.hex_c6.Def_SscNativeRun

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


open Ssc Ssc.StackCode Ssc.NativeStack

/-- A caller can invoke an arbitrary finite entry machine while its private work stacks
remain available at the same addresses. The native machine's space and time are separate. -/
theorem solution {k q : ℕ} (p : Ports k) (M : Machine q) (bank : Banks k)
    (word : List Symbol) (answer : List Bool→Prop) (t S : ℕ) (run : HaltsUsing M word answer t S) :
    ∃ bits, answer bits ∧ ∃ u≤4*t+7*S+10,
      Run (call p M) ((pack bank).length+8*S+10)
        (.enter,frame p bank [] (bodyBits word)) u (.done,frame p bank [] bits) := by
  obtain ⟨c,pos,lo,hi,bits,endAt,halt,out,accepted,left,inputSize,width,visits⟩ := run
  have origin := visits 0 (by omega) (Turing.TM0.init word) 0 rfl
  have path := segmentOfAfter M word t endAt (lo:=lo) (hi:=hi)
    (fun j hj w reach => visits j hj w.1 w.2 reach)
  let T := initial word
  have ini : (Turing.TM0.init word : Cfg q)=(native (0 : Fin (q+1)) T 0).1 := by
    change (⟨0,Turing.Tape.mk₂ [] word⟩ : Cfg q)=⟨0,realize T⟩
    rw [show realize T=Turing.Tape.mk₂ [] word from actualInput word]
  have room : Bounded T lo hi 0 := initialBound word left origin.2 inputSize
  obtain ⟨j,Y,final_,fits,mid,midTime,exec⟩ := simulateSegment p M bank path 0 T ini room
  change c=(native j Y pos).1 at final_
  have noMore : M j Y.head=none := by
    rw [final_] at halt
    cases hm : M j Y.head
    · rfl
    · simp [native,Turing.TM0.step,show (realize Y).head=Y.head from rfl,hm] at halt
  have ⟨tail,rest⟩ := reported j Y pos bits (final_ ▸ out)
  have measure := congrArg List.length rest
  simp only [List.length_cons,List.length_map,List.length_append] at measure
  have yl := fits.1
  have yr := fits.2
  have leftLength : Y.left.length+Y.right.length≤S := by omega
  have totalInput : word.length≤S := by omega
  have inputCells := frameWordSize p bank [] (bodyBits word)
  have nbits : (bodyBits word).length=2*word.length := by simpa [bodyBits,binaryTape] using binary_length word
  simp only [List.length_nil, Nat.add_zero, nbits] at inputCells
  obtain ⟨a,ta,read⟩ := entryTrace p M bank word
  obtain ⟨b,tb,write⟩ := outputTrace p M bank j Y bits tail noMore rest
  let cap := (pack bank).length+8*S+10
  have initSpace : (pack (frame p bank [] (bodyBits word))).length+a≤cap := by dsimp [cap]; omega
  have endSize := frameSize p bank Y fits
  have lastSpace : (pack (frame p bank (bodyBits Y.left) (bodyBits Y.right))).length+b≤cap := by dsimp [cap]; omega
  have start := peakTrace read initSpace
  have core := bodyRun p M (widenRun exec (by change (pack bank).length+2*(hi-lo+1).toNat+4≤cap; dsimp [cap]; omega))
  have finish := peakTrace write lastSpace
  refine ⟨bits,accepted,a+mid+b,by omega,?_⟩
  exact (start.concatenate core).concatenate finish
