-- Prove2me | solution 1 for ssc_tm_filled_agreement
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:16.997333+00:00
-- url     : https://prove2.me/submissions/6a388bf5-4ead-457d-9033-58147574b990

import Definitions.hex_02.hex_76.Def_SscFillTrack
import Mathlib.Data.List.GetD
namespace FilledAgreementProof
open Ssc

private theorem pairLookup (xs : List Symbol) (j : ℕ) :
    (filledTrack xs)[2*j]?=xs[j]? ∧ (filledTrack xs)[2*j+1]?=xs[j]? := by
  induction xs generalizing j with
  | nil => simp [filledTrack]
  | cons x xs ih =>
    cases j with
    | zero => simp [filledTrack]
    | succ k =>
      change (x::x::filledTrack xs)[2*(k+1)]?=(x::xs)[k+1]? ∧
        (x::x::filledTrack xs)[2*(k+1)+1]?=(x::xs)[k+1]?
      rw [show 2*(k+1)=(2*k+1)+1 by omega]
      simp only [List.getElem?_cons_succ]
      exact ih k

private theorem copies (word : List Symbol) (j : ℤ) :
    (Turing.Tape.mk₂ [] (filledTrack word)).nth (2*j)=(Turing.Tape.mk₂ [] word).nth j ∧
    (Turing.Tape.mk₂ [] (filledTrack word)).nth (2*j+1)=(Turing.Tape.mk₂ [] word).nth j := by
  cases j with
  | ofNat n =>
    change (Turing.Tape.mk₂ [] (filledTrack word)).nth (2*(n:ℤ))=(Turing.Tape.mk₂ [] word).nth (n:ℤ) ∧
      (Turing.Tape.mk₂ [] (filledTrack word)).nth (2*(n:ℤ)+1)=(Turing.Tape.mk₂ [] word).nth (n:ℤ)
    rw [show 2*(n:ℤ)=((2*n:ℕ):ℤ) by omega,show ((2*n:ℕ):ℤ)+1=((2*n+1:ℕ):ℤ) by omega]
    simp only [Turing.Tape.mk₂,Turing.Tape.mk'_nth_nat,Turing.ListBlank.nth_mk,List.getI_eq_getElem?_getD,(pairLookup word n).1,(pairLookup word n).2,true_and]
  | negSucc n =>
    rw [show 2*(Int.negSucc n)=Int.negSucc (2*n+1) by omega,show Int.negSucc (2*n+1)+1=Int.negSucc (2*n) by omega]
    change (Turing.ListBlank.mk ([]:List Symbol)).nth (2*n+1)=(Turing.ListBlank.mk ([]:List Symbol)).nth n ∧ (Turing.ListBlank.mk ([]:List Symbol)).nth (2*n)=(Turing.ListBlank.mk ([]:List Symbol)).nth n
    simp [Turing.ListBlank.nth_mk,List.getI_eq_getElem?_getD]

end FilledAgreementProof

theorem solution (word : List Ssc.Symbol) (q : ℕ) (lo hi : ℤ) :
    let original : Ssc.Cfg q × ℤ := (Turing.TM0.init word,0)
    let start : Ssc.Cfg (Ssc.trackStates q) × ℤ := (⟨Ssc.trackLive 0,Ssc.filledTape word⟩,1)
    Ssc.OnTrack 1 lo hi original start ∧ ∀ j : ℤ, Ssc.cell start (2*j)=Ssc.cell original j := by
  refine ⟨⟨rfl,by simp,?_⟩,?_⟩
  · intro j _ _
    change (Ssc.filledTape word).nth (1+2*j-1)=(Turing.Tape.mk₂ [] word).nth (j-0)
    rw [Ssc.filledTape,Turing.Tape.move_right_nth,show 1+2*j-1+1=2*j+1 by omega,sub_zero]
    exact (FilledAgreementProof.copies word j).2
  · intro j
    change (Ssc.filledTape word).nth (2*j-1)=(Turing.Tape.mk₂ [] word).nth (j-0)
    rw [Ssc.filledTape,Turing.Tape.move_right_nth,show 2*j-1+1=2*j by omega,sub_zero]
    exact (FilledAgreementProof.copies word j).1
