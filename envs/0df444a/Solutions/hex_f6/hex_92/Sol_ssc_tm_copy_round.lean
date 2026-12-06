-- Prove2me | solution 1 for ssc_tm_copy_round
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:05.796437+00:00
-- url     : https://prove2.me/submissions/70999cf3-4a97-4e55-8173-e6c6ae959ce4

import Definitions.hex_95.hex_4a.Def_SscCopy
namespace CopyProof
open Ssc

private def back (s : Fin 9) (b : Symbol) (L R : List Symbol) (p : ℤ) : Cfg 35 × ℤ :=
  (⟨copyLabel s b,(Turing.Tape.mk₂ L R).move .left⟩,p)

private theorem tapeLeft (L R : List Symbol) (x : Symbol) :
    (Turing.Tape.mk₂ (x::L) R).move .left=Turing.Tape.mk₂ L (x::R) := by
  simp [Turing.Tape.mk₂,Turing.Tape.move_left_mk',Turing.ListBlank.tail_mk,Turing.ListBlank.head_mk,Turing.ListBlank.cons_mk]

private theorem backCons (s : Fin 9) (b x : Symbol) (L R : List Symbol) (p : ℤ) :
    back s b (x::L) R p=copyCfg s b L (x::R) p := by simp [back,copyCfg,tapeLeft]

private theorem joined {lo hi : ℤ} {x y z : Cfg 35 × ℤ} {t u : ℕ}
    (first : Segment copyMachine lo hi x t y) (second : Segment copyMachine lo hi y u z) :
    Segment copyMachine lo hi x (t+u) z := by
  induction first with
  | stop _ _ => simpa using second
  | cons bounds action _ ih => simpa [Nat.succ_add] using Segment.cons bounds action (ih second)

private theorem oneStep {lo hi : ℤ} {x y : Cfg 35 × ℤ} (h : advance copyMachine x=some y)
    (hx : lo≤x.2 ∧ x.2≤hi) (hy : lo≤y.2 ∧ y.2≤hi) : Segment copyMachine lo hi x 1 y :=
  .cons hx h (.stop y hy)

private theorem label {s t : Fin 9} {b c x : Symbol} {u : Turing.TM0.Stmt Symbol}
    (h : copyAction (s,symbolIndex b) x=some ((t,symbolIndex c),u)) :
    copyMachine (copyLabel s b) x=some (copyLabel t c,u) := by simp [copyMachine,copyLabel,h]

private theorem right (s t : Fin 9) (b c x : Symbol) (L R : List Symbol) (p : ℤ)
    (h : copyAction (s,symbolIndex b) x=some ((t,symbolIndex c),.move .right)) :
    advance copyMachine (copyCfg s b L (x::R) p)=some (copyCfg t c (x::L) R (p+1)) := by
  simp [advance,Turing.TM0.step,displacement,copyCfg,show (Turing.Tape.mk₂ L (x::R)).head=x from rfl,label h]
  rfl

private theorem left (s t : Fin 9) (b c x : Symbol) (L R : List Symbol) (p : ℤ)
    (h : copyAction (s,symbolIndex b) x=some ((t,symbolIndex c),.move .left)) :
    advance copyMachine (copyCfg s b L (x::R) p)=some (back t c L (x::R) (p-1)) := by
  simp [advance,Turing.TM0.step,displacement,copyCfg,back,show (Turing.Tape.mk₂ L (x::R)).head=x from rfl,label h,Int.sub_eq_add_neg]

private theorem write (s t : Fin 9) (b c x y : Symbol) (L R : List Symbol) (p : ℤ)
    (h : copyAction (s,symbolIndex b) x=some ((t,symbolIndex c),.write y)) :
    advance copyMachine (copyCfg s b L (x::R) p)=some (copyCfg t c L (y::R) p) := by
  simp [advance,Turing.TM0.step,displacement,copyCfg,show (Turing.Tape.mk₂ L (x::R)).head=x from rfl,label h]
  rfl

private theorem scanR (s : Fin 9) (b : Symbol) (xs L R : List Symbol) (p lo hi : ℤ)
    (keep : ∀ x∈xs, copyAction (s,symbolIndex b) x=some ((s,symbolIndex b),.move .right))
    (hlo : lo≤p) (hhi : p+xs.length≤hi) :
    Segment copyMachine lo hi (copyCfg s b L (xs++R) p) xs.length (copyCfg s b (xs.reverse++L) R (p+xs.length)) := by
  induction xs generalizing L p with
  | nil => simpa using Segment.stop (M:=copyMachine) (copyCfg s b L R p) (show lo≤p ∧ p≤hi from ⟨hlo,by simpa using hhi⟩)
  | cons x xs ih =>
    have last : p+1+(xs.length:ℤ)=p+((x::xs).length:ℤ) := by simp; omega
    have pass := right s s b b x L (xs++R) p (keep _ (by simp))
    have tail := ih (x::L) (p+1) (fun a h => keep _ (List.mem_cons_of_mem _ h)) (by omega) (last ▸ hhi)
    have run := Segment.cons (show lo≤p ∧ p≤hi from ⟨hlo,by simp at hhi; omega⟩) pass tail
    simpa only [List.cons_append,List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,last] using run

private theorem scanL (s : Fin 9) (b : Symbol) (xs L R : List Symbol) (p lo hi : ℤ)
    (keep : ∀ x∈xs, copyAction (s,symbolIndex b) x=some ((s,symbolIndex b),.move .left))
    (hlo : lo≤p-xs.length) (hhi : p≤hi) :
    Segment copyMachine lo hi (back s b (xs++L) R p) xs.length (back s b L (xs.reverse++R) (p-xs.length)) := by
  induction xs generalizing R p with
  | nil => simpa using Segment.stop (M:=copyMachine) (back s b L R p) (show lo≤p ∧ p≤hi from ⟨by simpa using hlo,hhi⟩)
  | cons x xs ih =>
    have last : p-1-(xs.length:ℤ)=p-((x::xs).length:ℤ) := by simp; omega
    have pass := left s s b b x (xs++L) R p (keep _ (by simp))
    have tail := ih (x::R) (p-1) (fun a h => keep _ (List.mem_cons_of_mem _ h)) (last ▸ hlo) (by omega)
    have run := Segment.cons (show lo≤p ∧ p≤hi from ⟨by simp at hlo; omega,hhi⟩) pass tail
    simpa only [List.cons_append,List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,last,backCons] using run

private theorem outward (b : Symbol) (xs ys L R : List Symbol) (p lo hi : ℤ)
    (cx : Symbol.blank∉xs) (cy : Symbol.blank∉ys) (hlo : lo≤p) (hhi : p+xs.length+1+ys.length≤hi) :
    let corridor := xs++.blank::ys
    Segment copyMachine lo hi (copyCfg 2 b L (corridor++R) p) corridor.length
      (copyCfg 3 b (corridor.reverse++L) R (p+corridor.length)) := by
  let L₁ := xs.reverse++L
  let p₁ := p+xs.length
  have first := scanR 2 b xs L (.blank::ys++R) p lo hi (fun x hx => by
    have ne : x≠.blank := fun h => cx (h ▸ hx)
    simp [copyAction,ne]) hlo (by omega)
  have cross := right 2 3 b b .blank L₁ (ys++R) p₁ rfl
  have one := oneStep cross (show lo≤p₁ ∧ p₁≤hi by dsimp [p₁]; omega)
    (show lo≤p₁+1 ∧ p₁+1≤hi by dsimp [p₁]; omega)
  have second := scanR 3 b ys (.blank::L₁) R (p₁+1) lo hi (fun y hy => by
    have ne : y≠.blank := fun e => cy (e ▸ hy)
    simp [copyAction,ne]) (by dsimp [p₁]; omega) hhi
  have run := joined (joined first one) second
  have time : xs.length+1+ys.length=(xs++.blank::ys).length := by simp; omega
  have pos : p₁+1+ys.length=p+((xs++.blank::ys).length:ℤ) := by simp [p₁]; omega
  simpa [L₁,List.append_assoc,List.reverse_append,time,pos] using run

private theorem inward (b : Symbol) (xs ys L R : List Symbol) (p lo hi : ℤ)
    (cx : Symbol.blank∉xs) (cy : Symbol.blank∉ys) (hlo : lo≤p-xs.length-1-ys.length) (hhi : p≤hi) :
    let corridor := xs++.blank::ys
    Segment copyMachine lo hi (back 5 b (corridor++L) R p) corridor.length
      (back 6 b L (corridor.reverse++R) (p-corridor.length)) := by
  let R₁ := xs.reverse++R
  let p₁ := p-xs.length
  have first := scanL 5 b xs (.blank::ys++L) R p lo hi (fun x hx => by
    have ne : x≠.blank := fun h => cx (h ▸ hx)
    simp [copyAction,ne]) (by omega) hhi
  have cross := left 5 6 b b .blank (ys++L) R₁ p₁ rfl
  have one := oneStep cross (show lo≤p₁ ∧ p₁≤hi by dsimp [p₁]; omega)
    (show lo≤p₁-1 ∧ p₁-1≤hi by dsimp [p₁]; omega)
  have second := scanL 6 b ys L (.blank::R₁) (p₁-1) lo hi (fun y hy => by
    have ne : y≠.blank := fun e => cy (e ▸ hy)
    simp [copyAction,ne]) hlo (by dsimp [p₁]; omega)
  change Segment copyMachine lo hi (back 5 b (xs++(.blank::(ys++L))) R p) xs.length (back 5 b (.blank::(ys++L)) R₁ p₁) at first
  rw [backCons 5 b .blank (ys++L) R₁ p₁] at first
  have run := joined (joined first one) second
  have time : xs.length+1+ys.length=(xs++.blank::ys).length := by simp; omega
  have pos : p₁-1-ys.length=p-((xs++.blank::ys).length:ℤ) := by simp [p₁]; omega
  simpa [R₁,List.append_assoc,List.reverse_append,time,pos] using run

end CopyProof

theorem solution (x : Ssc.Symbol) (afterSource beforeCopy left right : List Ssc.Symbol) (pos lo hi : ℤ)
    (hx : x≠.blank) (src : Ssc.Symbol.blank∉afterSource) (dst : Ssc.Symbol.blank∉beforeCopy)
    (low : lo≤pos) (high : pos+1+afterSource.length+1+beforeCopy.length≤hi) :
    let corridor := afterSource++.blank::beforeCopy
    Ssc.Segment Ssc.copyMachine lo hi (Ssc.copyCfg 0 .blank left (x::corridor++ .blank::right) pos)
      (2*corridor.length+6) (Ssc.copyCfg 0 .blank (x::left) (corridor++x::right) (pos+1)) := by
  let corridor := afterSource++.blank::beforeCopy
  let target : ℤ := pos+1+corridor.length
  have top : target≤hi := by dsimp [target,corridor]; simp at *; omega
  have nPos : 0<corridor.length := by simp [corridor]
  have mark := CopyProof.write 0 1 .blank x x .blank left (corridor++ .blank::right) pos (by simp [Ssc.copyAction,hx])
  have start := CopyProof.right 1 2 x x .blank left (corridor++ .blank::right) pos rfl
  have outward := CopyProof.outward x afterSource beforeCopy (.blank::left) (.blank::right) (pos+1) lo hi
    src dst (by omega) (by omega)
  change Ssc.Segment Ssc.copyMachine lo hi (Ssc.copyCfg 2 x (.blank::left) (corridor++ .blank::right) (pos+1)) corridor.length
    (Ssc.copyCfg 3 x (corridor.reverse++ .blank::left) (.blank::right) target) at outward
  have write := CopyProof.write 3 4 x x .blank x (corridor.reverse++ .blank::left) right target (by cases x <;> rfl)
  have back := CopyProof.left 4 5 x x x (corridor.reverse++ .blank::left) right target rfl
  have hit : corridor.reverse=beforeCopy.reverse++.blank::afterSource.reverse := by simp [corridor,List.reverse_append,List.append_assoc]
  have endPos : target-1-(corridor.length:ℤ)=pos := by dsimp [target]; omega
  have backLo : lo≤target-1-beforeCopy.reverse.length-1-afterSource.reverse.length := by
    simp only [List.length_reverse]
    dsimp [target,corridor]
    simp
    omega
  have inward := CopyProof.inward x beforeCopy.reverse afterSource.reverse (.blank::left) (x::right) (target-1) lo hi
    (by simpa using dst) (by simpa using src) backLo (by omega)
  dsimp only at inward
  rw [←hit,List.length_reverse,List.reverse_reverse,endPos,CopyProof.backCons] at inward
  have restore := CopyProof.write 6 7 x x .blank x left (corridor++x::right) pos (by cases x <;> rfl)
  have next := CopyProof.right 7 0 x .blank x left (corridor++x::right) pos rfl
  have bp : lo≤pos ∧ pos≤hi := ⟨low,by dsimp [target] at top; omega⟩
  have bt : lo≤target ∧ target≤hi := ⟨by dsimp [target]; omega,top⟩
  have bn : lo≤pos+1 ∧ pos+1≤hi := by dsimp [target] at top; omega
  have bc : lo≤target-1 ∧ target-1≤hi := by dsimp [target] at *; omega
  have startRun := Ssc.Segment.cons bp mark (Ssc.Segment.cons bp start outward)
  have turnRun := Ssc.Segment.cons bt write (Ssc.Segment.cons bt back inward)
  have endRun := Ssc.Segment.cons bp restore (CopyProof.oneStep next bp bn)
  have run := CopyProof.joined (CopyProof.joined startRun turnRun) endRun
  have count : corridor.length+1+1+(corridor.length+1+1)+(1+1)=2*corridor.length+6 := by omega
  simpa only [count,List.cons_append] using run
