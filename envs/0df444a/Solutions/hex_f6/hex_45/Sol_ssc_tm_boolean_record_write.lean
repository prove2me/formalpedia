-- Prove2me | solution 1 for ssc_tm_boolean_record_write
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:04.65347+00:00
-- url     : https://prove2.me/submissions/6cbef863-b33c-49f2-9d4e-a4036704087f

import Definitions.hex_60.hex_e6.Def_SscBooleanRecordMachine
open Ssc

private theorem moveLeft (x : Symbol) (L R : List Symbol) :
    (Turing.Tape.mk₂ (x::L) R).move .left=Turing.Tape.mk₂ L (x::R) := by
  simp [Turing.Tape.mk₂,Turing.Tape.move_left_mk',Turing.ListBlank.tail_mk,Turing.ListBlank.head_mk,Turing.ListBlank.cons_mk]

private theorem writeCfg {a b : Fin 9} (L R : List Symbol) {x y : Symbol} (p : ℤ)
    (h : booleanRecordMachine a x=some (b,.write y)) :
    advance booleanRecordMachine (booleanRecordCfg a L (x::R) p)=some (booleanRecordCfg b L (y::R) p) := by
  have hd : (Turing.Tape.mk₂ L (x::R)).head=x := rfl
  have wr : (Turing.Tape.mk₂ L (x::R)).write y=Turing.Tape.mk₂ L (y::R) := rfl
  simp [advance,displacement,booleanRecordCfg,Turing.TM0.step,hd,h,wr]

private theorem join {lo hi : ℤ} {x y z : Cfg 8 × ℤ} {t u : ℕ}
    (a : Segment booleanRecordMachine lo hi x t y) (b : Segment booleanRecordMachine lo hi y u z) :
    Segment booleanRecordMachine lo hi x (t+u) z := by
  induction a with
  | stop => simpa using b
  | cons bounds step _ ih => simpa [Nat.succ_add] using Segment.cons bounds step (ih b)

private theorem fill (n : ℕ) (L R : List Symbol) (lo hi p : ℤ) (hL : lo≤p) (hR : p+n≤hi) :
    Segment booleanRecordMachine lo hi
      (booleanRecordCfg 6 L (List.replicate n .one++R) p) (2*n)
      (booleanRecordCfg 6 (List.replicate n .zero++L) R (p+n)) := by
  induction n generalizing L p with
  | zero =>
    simpa using (Segment.stop (M:=booleanRecordMachine) (booleanRecordCfg 6 L R p)
      (show lo≤p ∧ p≤hi by omega))
  | succ n ih =>
    let tail := List.replicate n Symbol.one++R
    have bounds : lo≤p ∧ p≤hi := by omega
    have write : advance booleanRecordMachine (booleanRecordCfg 6 L (.one::tail) p)=
        some (booleanRecordCfg 5 L (.zero::tail) p) := writeCfg _ _ _ rfl
    have move : advance booleanRecordMachine (booleanRecordCfg 5 L (.zero::tail) p)=
        some (booleanRecordCfg 6 (.zero::L) tail (p+1)) := rfl
    have run := Segment.cons bounds write (Segment.cons bounds move (ih (.zero::L) (p+1) (by omega) (by omega)))
    have iw : List.replicate (n+1) Symbol.one++R=Symbol.one::tail := by rw [List.replicate_succ]; rfl
    have ow : List.replicate (n+1) Symbol.zero++L=List.replicate n .zero++Symbol.zero::L := by
      rw [List.replicate_succ',List.append_assoc]; rfl
    rw [iw,ow,show 2*(n+1)=2*n+1+1 by omega,show p+((n+1:ℕ):ℤ)=p+1+(n:ℤ) by omega]
    exact run

private def rewound (xs L R : List Symbol) (p : ℤ) : Cfg 8 × ℤ :=
  (⟨7,(Turing.Tape.mk₂ (xs++Symbol.sep::L) R).move .left⟩,p+xs.length)

private theorem rewind (xs L R : List Symbol) (p lo hi : ℤ) (valid : Symbol.sep∉xs)
    (low : lo≤p) (atRight : p+xs.length≤hi) (next : p+1≤hi) :
    Segment booleanRecordMachine lo hi (rewound xs L R p) (xs.length+1)
      (booleanRecordCfg 8 (.sep::L) (xs.reverse++R) (p+1)) := by
  induction xs generalizing R with
  | nil =>
    have step : advance booleanRecordMachine (booleanRecordCfg 7 L (.sep::R) p)=
        some (booleanRecordCfg 8 (.sep::L) R (p+1)) := rfl
    simpa [rewound,moveLeft,booleanRecordCfg] using
      Segment.cons (show lo≤p ∧ p≤hi by omega) step (Segment.stop _ (show lo≤p+1 ∧ p+1≤hi by omega))
  | cons x xs ih =>
    have h : x≠.sep := fun e=>valid (e ▸ List.mem_cons_self)
    have step : advance booleanRecordMachine (rewound (x::xs) L R p)=some (rewound xs L (x::R) p) := by
      have act : booleanRecordMachine 7 x=some (7,.move .left) := by change (if x=.sep then _ else _)=_; rw [if_neg h]
      simp [rewound,moveLeft,advance,displacement,act,Turing.TM0.step,
        show (Turing.Tape.mk₂ (xs++Symbol.sep::L) (x::R)).head=x by rfl]
      omega
    have run := ih (x::R) (fun hh=>valid (List.mem_cons_of_mem x hh)) (by simpa using (show p+xs.length≤hi by simp at atRight; omega))
    have b : lo≤(rewound (x::xs) L R p).2 ∧ (rewound (x::xs) L R p).2≤hi := by
      simp [rewound] at *; omega
    simpa [List.reverse_cons,List.append_assoc] using Segment.cons b step run

theorem solution (b : Bool) (k : ℕ) (L R : List Ssc.Symbol) (p : ℤ) :
    let word := Ssc.bit b::Ssc.unary (k+1)++R
    let out := Ssc.bit b::(List.replicate k Ssc.Symbol.zero++Ssc.Symbol.sep::R)
    Ssc.Segment Ssc.booleanRecordMachine p (p+k+2) (Ssc.booleanRecordCfg 0 L word p) (3*(k+1)+4)
      (Ssc.booleanRecordCfg 8 (.sep::L) out (p+1)) := by
  let hi := p+k+2
  let d := bit b
  let tail := List.replicate k Symbol.one++Symbol.sep::R
  let target := List.replicate k Symbol.zero++[d]
  let first : Fin 9 := if b then 2 else 1
  let writeState : Fin 9 := if b then 4 else 3
  have h0 : p≤p ∧ p≤hi := by dsimp [hi]; omega
  have h1 : p≤p+1 ∧ p+1≤hi := by dsimp [hi]; omega
  have h2 : p≤p+2 ∧ p+2≤hi := by dsimp [hi]; omega
  have enter : advance booleanRecordMachine (booleanRecordCfg 0 L (d::.one::tail) p)=
      some (booleanRecordCfg first L (.sep::.one::tail) p) := by apply writeCfg; cases b <;> rfl
  have step : advance booleanRecordMachine (booleanRecordCfg first L (.sep::.one::tail) p)=
      some (booleanRecordCfg writeState (.sep::L) (.one::tail) (p+1)) := by cases b <;> rfl
  have store : advance booleanRecordMachine (booleanRecordCfg writeState (.sep::L) (.one::tail) (p+1))=
      some (booleanRecordCfg 5 (.sep::L) (d::tail) (p+1)) := by apply writeCfg; cases b <;> rfl
  have move : advance booleanRecordMachine (booleanRecordCfg 5 (.sep::L) (d::tail) (p+1))=
      some (booleanRecordCfg 6 (d::.sep::L) tail (p+2)) := by
    change some (_,p+1+1)=some (_,p+2)
    rw [show p+1+1=p+2 by omega]
    rfl
  have filled := fill k (d::.sep::L) (.sep::R) p hi (p+2) h2.1 (by dsimp [hi]; omega)
  have back : advance booleanRecordMachine (booleanRecordCfg 6 (target++.sep::L) (.sep::R) hi)=
      some (rewound target L (.sep::R) p) := by
    have hd : (Turing.Tape.mk₂ (target++.sep::L) (.sep::R)).head=.sep := rfl
    have act : booleanRecordMachine 6 .sep=some (7,.move .left) := rfl
    simp only [advance,displacement,Turing.TM0.step,booleanRecordCfg,rewound,hd,act,Option.map_some,
      Option.some.injEq,Prod.mk.injEq,true_and]
    simp [hi,target]; omega
  have valid : Symbol.sep∉target := by cases b <;> simp [target,d,bit]
  have last := rewind target L (.sep::R) p p hi valid le_rfl (by simp [target,hi]; omega) h1.2
  have endSeg := Segment.cons (show p≤hi ∧ hi≤hi by dsimp [hi]; omega) back last
  have endSeg' : Segment booleanRecordMachine p hi
      (booleanRecordCfg 6 (List.replicate k .zero++d::.sep::L) (.sep::R) (p+2+k))
      (target.length+1+1) (booleanRecordCfg 8 (.sep::L) (target.reverse++.sep::R) (p+1)) := by
    simpa [target,List.append_assoc,show p+2+(k:ℤ)=hi by dsimp [hi]; omega] using endSeg
  have all := Segment.cons h0 enter (Segment.cons h0 step (Segment.cons h1 store (Segment.cons h1 move (join filled endSeg'))))
  convert all using 1 <;> simp [unary,d,target,List.replicate_succ,tail,List.append_assoc] <;> omega
