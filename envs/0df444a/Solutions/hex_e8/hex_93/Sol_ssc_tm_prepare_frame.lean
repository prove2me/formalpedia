-- Prove2me | solution 1 for ssc_tm_prepare_frame
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:27.248094+00:00
-- url     : https://prove2.me/submissions/16bfd4d3-7c92-46d2-8371-0acfad3a63f9

import Theorems.hex_87.hex_8e.Thm_ssc_tm_copy_past_prefix
import Theorems.hex_b6.hex_8b.Thm_ssc_tm_clear_margin
import Theorems.hex_c1.hex_15.Thm_ssc_tm_sequence


theorem solution (word left : List Ssc.Symbol) (b : ℕ) (base : ℤ)
    (clean : Ssc.Symbol.blank∉word) (stop : word.headD .blank≠Ssc.Symbol.zero) :
    let n := word.length
    let start := Ssc.copyCfg 0 .blank left (word++ .blank::List.replicate b .zero++List.replicate n .blank) base
    let finish := Ssc.clearCfg 0 (List.replicate b .blank++ .blank::word.reverse++left) word (base+n+1+b)
    let t := n*(2*(n+b)+6)+2+2*b
    Ssc.Segment Ssc.frameMachine base (base+2*n+b+1) (Ssc.liftPos (Ssc.firstLabel 1) start) t
      (Ssc.liftPos (Ssc.secondLabel 35) finish) ∧
      Turing.TM0.step Ssc.frameMachine (Ssc.liftPos (Ssc.secondLabel 35) finish).1=none := by
  let n := word.length
  let pad := List.replicate b Ssc.Symbol.zero
  let start := Ssc.copyCfg 0 .blank left (word++ .blank::pad++List.replicate n .blank) base
  let mid := Ssc.copyCfg 8 .blank (.blank::word.reverse++left) (pad++word) (base+n+1)
  let finish := Ssc.clearCfg 0 (List.replicate b .blank++ .blank::word.reverse++left) word (base+n+1+b)
  let hi := base+2*(n:ℤ)+b+1
  obtain ⟨copy,halt⟩ := ssc_tm_copy_past_prefix word pad left [] base clean (by simp [pad])
  have seg : Ssc.Segment Ssc.copyMachine base hi start (n*(2*(n+b)+6)+1) mid := by
    simpa [hi,mid,start,n,pad] using copy
  have stop1 : Turing.TM0.step Ssc.copyMachine mid.1=none := by simpa [mid,n] using halt
  have clear := ssc_tm_clear_margin b (.blank::word.reverse++left) word (base+n+1) base hi
    (by omega) (by dsimp [hi]; omega) stop
  have next : Ssc.Segment Ssc.clearZeros base hi (⟨0,mid.1.Tape⟩,mid.2) (2*b) finish := by
    simpa only [finish,mid,Ssc.clearCfg,Ssc.copyCfg,pad,List.append_assoc] using clear.1
  obtain ⟨ran,endState⟩ := ssc_tm_sequence Ssc.copyMachine Ssc.clearZeros seg stop1 next
  refine ⟨ran,endState ?_⟩
  simpa only [finish,List.append_assoc] using clear.2
