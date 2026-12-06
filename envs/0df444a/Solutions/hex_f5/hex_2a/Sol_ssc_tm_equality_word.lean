-- Prove2me | solution 1 for ssc_tm_equality_word
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:01.615344+00:00
-- url     : https://prove2.me/submissions/b0ce901a-62dd-4db9-ac00-38b20402feef

import Definitions.hex_83.hex_e2.Def_SscEqualityMachine
import Theorems.hex_e2.hex_7a.Thm_ssc_tm_segment
private def atScan (state : Fin 8) (left right : List Ssc.Symbol) (pos : ℤ) : Ssc.Cfg 7 × ℤ :=
  (⟨state,Turing.Tape.mk₂ left right⟩,pos)

private theorem scanTape (xs : List Ssc.Symbol) (word : Ssc.Symbol.blank ∉ xs)
    (seen : Bool × Bool) (left : List Ssc.Symbol) (pos lo hi : ℤ)
    (low : lo≤pos) (high : pos+xs.length+1≤hi) :
    let final := xs.foldl Ssc.equalityObserve seen
    let ans := !(final.1 && final.2)
    ∃ T, Ssc.Segment Ssc.equalityMachine lo hi (atScan (Ssc.equalityState seen) left xs pos)
      (xs.length+4) (⟨7,T⟩,pos+xs.length) ∧ Ssc.outputAt (q:=7) ⟨7,T⟩ [ans] := by
  induction xs generalizing seen left pos with
  | nil =>
    rcases seen with ⟨x,y⟩
    let ans := !(x && y)
    let T := Turing.Tape.mk₂ left [Ssc.bit ans,Ssc.Symbol.sep]
    have blank : (default:Ssc.Symbol)=Ssc.Symbol.blank := rfl
    refine ⟨T,?_,?_⟩
    · have h0 : lo≤pos ∧ pos≤hi := by simp at high; omega
      have h1 : lo≤pos+1 ∧ pos+1≤hi := by simp at high; omega
      simp only [List.length_nil,Int.natCast_zero,add_zero,Nat.zero_add]
      apply Ssc.Segment.cons (y:=atScan 4 left [Ssc.bit ans] pos) h0
      · cases x <;> cases y <;> simp [atScan,Ssc.advance,Ssc.equalityState,Ssc.equalityMachine,
          Ssc.displacement,Turing.TM0.step,Turing.Tape.mk₂,Turing.Tape.write,Ssc.bit,ans,blank] <;> rfl
      apply Ssc.Segment.cons (y:=atScan 5 (Ssc.bit ans::left) [] (pos+1)) h0
      · rfl
      apply Ssc.Segment.cons (y:=atScan 6 (Ssc.bit ans::left) [.sep] (pos+1)) h1
      · simp [atScan,Ssc.advance,Ssc.equalityMachine,Ssc.displacement,Turing.TM0.step,
          Turing.Tape.mk₂,Turing.Tape.write]
        rfl
      refine Ssc.Segment.cons (y:=(⟨7,T⟩,pos)) h1 ?_ (.stop _ h0)
      simp [atScan,Ssc.advance,Ssc.displacement,Ssc.equalityMachine,T,Turing.TM0.step,Turing.Tape.mk₂]
    · constructor
      · intro i
        obtain rfl := Fin.eq_zero i
        rfl
      · rfl
  | cons a xs ih =>
    have part : Ssc.Symbol.blank ∉ xs := fun h => word (List.mem_cons_of_mem _ h)
    have sub : a≠Ssc.Symbol.blank := fun h => word (h ▸ List.mem_cons_self)
    have step : Ssc.advance Ssc.equalityMachine (atScan (Ssc.equalityState seen) left (a::xs) pos)=
        some (atScan (Ssc.equalityState (Ssc.equalityObserve seen a)) (a::left) xs (pos+1)) := by
      rcases seen with ⟨b,c⟩
      cases a <;> cases b <;> cases c <;> first | contradiction | rfl
    obtain ⟨T,rest,out⟩ := ih part (Ssc.equalityObserve seen a) (a::left) (pos+1) (by omega) (by simp at high; omega)
    have run := Ssc.Segment.cons (show lo≤pos ∧ pos≤hi by simp at high; omega) step rest
    refine ⟨T,?_,out⟩
    convert run using 1 <;> simp <;> omega

private theorem flags (xs : List Bool) (s : Bool × Bool) :
    (xs.map Ssc.bit).foldl Ssc.equalityObserve s =
      (s.1 || xs.any (!·),s.2 || xs.any id) := by
  induction xs generalizing s with
  | nil => simp
  | cons b xs ih =>
    cases b <;> rcases s with ⟨c,d⟩ <;> cases c <;> cases d <;>
      simp [Ssc.bit,Ssc.equalityObserve,ih]

private theorem tailMeaning (xs : List Bool) :
    (!((xs.any (!·)) && xs.any id)) = Ssc.Entry.equal.eval xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases x <;> simp [Ssc.Entry.eval,List.all_eq_not_any_not]
    rfl

theorem solution (header : List Ssc.Symbol) (args : List Bool) (valid : Ssc.Symbol.blank ∉ header) :
    let input := header++Ssc.Symbol.sep::args.map Ssc.bit
    Ssc.HaltsUsing Ssc.equalityMachine input (fun out => out=[Ssc.Entry.equal.eval args])
      (input.length+4) (input.length+2) := by
  let input := header++Ssc.Symbol.sep::args.map Ssc.bit
  let len := input.length
  have bits : Ssc.Symbol.blank ∉ args.map Ssc.bit := by
    intro h
    obtain ⟨b,_,eq⟩ := List.mem_map.mp h
    cases b <;> cases eq
  have noBlank : Ssc.Symbol.blank ∉ input := by simp [input,valid,bits]
  have start : Ssc.after Ssc.equalityMachine input 0=some (atScan (Ssc.equalityState (false,false)) [] input 0) := rfl
  obtain ⟨T,seg,ok⟩ := scanTape input noBlank (false,false) [] 0 0 ((len:ℤ)+1) le_rfl (by simp [len])
  have ⟨done,visits⟩ := ssc_tm_segment input start seg
  let final := input.foldl Ssc.equalityObserve (false,false)
  have value : (!(final.1 && final.2))=Ssc.Entry.equal.eval args := by
    simpa [final,input,List.foldl_append,Ssc.equalityObserve,flags] using tailMeaning args
  refine ⟨⟨7,T⟩,len,0,(len:ℤ)+1,[Ssc.Entry.equal.eval args],?_,?_,?_,rfl,le_rfl,?_,?_,?_⟩
  · change Ssc.after Ssc.equalityMachine input (len+4)=some (⟨7,T⟩,(len:ℤ))
    simpa only [Nat.zero_add,Int.zero_add] using done
  · rfl
  · change Ssc.outputAt (q:=7) ⟨7,T⟩ [!(final.1 && final.2)] at ok
    rw [value] at ok
    exact ok
  · dsimp [len,input]; omega
  · dsimp [len,input]; omega
  · intro j hj c p here
    exact visits j hj (c,p) (by simpa using here)
