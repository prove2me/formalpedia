-- Prove2me | solution 1 for ssc_tm_equality_query
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:30.851207+00:00
-- url     : https://prove2.me/submissions/a2987367-db72-4fea-9c65-95b34812ff59

import Definitions.hex_b7.hex_c1.Def_SscContraction
import Definitions.hex_83.hex_e2.Def_SscEqualityMachine
import Theorems.hex_f5.hex_2a.Thm_ssc_tm_equality_word
private theorem noBlankBit (b : Bool) : Ssc.bit b≠Ssc.Symbol.blank := by cases b <;> decide

private theorem noBlankNetwork (I : Ssc.D1.Input) : Ssc.Symbol.blank ∉ Ssc.D1.encode I := by
  have unary (k : ℕ) : Ssc.Symbol.blank ∉ Ssc.unary k := by simp [Ssc.unary]
  have entry {n : ℕ} (ports : List (Fin n)) (desc : List Bool) :
      Ssc.Symbol.blank ∉ Ssc.encodeTensorVertex ports desc := by
    simp [Ssc.encodeTensorVertex,unary,noBlankBit]
  simp [Ssc.D1.encode,Ssc.encodePortNetwork,unary,entry]

theorem solution (I : Ssc.D1.Input) (v : Ssc.D1.Vertex I) (args : List Bool) :
    let input := Ssc.D1.query I v args
    Ssc.HaltsUsing Ssc.equalityMachine input (fun out => out=[Ssc.Entry.equal.eval args])
      (input.length+4) (input.length+2) := by
  have run (tag : Ssc.Symbol) (hg : tag≠.blank) (k : ℕ) :
      let header := Ssc.D1.encode I ++ tag :: List.replicate k .one
      let input := header ++ Ssc.Symbol.sep :: args.map Ssc.bit
      Ssc.HaltsUsing Ssc.equalityMachine input (fun out => out=[Ssc.Entry.equal.eval args])
        (input.length+4) (input.length+2) :=
    ssc_tm_equality_word _ args (by simp [noBlankNetwork,hg.symm])
  cases v with
  | inl j => simpa [Ssc.D1.query,Ssc.unary,List.append_assoc] using run .zero (by decide) j.val
  | inr j => simpa [Ssc.D1.query,Ssc.unary,List.append_assoc] using run .one (by decide) j.val
