-- Prove2me | solution 1 for TaoFivePrimes.rh_batch01_height_all_moment_word_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-10-15T22:04:28.051069+00:00
-- url     : https://prove2.me/submissions/fb3f0b0e-9e63-47e7-ad2b-f691bfcb175c

import Mathlib
import Definitions.hex_77.hex_34.Def_TaoFivePrimes_RHBatch01AllMomentWords
import Definitions.hex_97.hex_7d.Def_TaoFivePrimes_RHBatch01NormalizedMomentArithmetic
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Theorems.hex_ff.hex_db.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block00
import Theorems.hex_93.hex_d7.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block01
import Theorems.hex_8e.hex_27.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block02
import Theorems.hex_b1.hex_e1.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block03
import Theorems.hex_3c.hex_8b.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block04
import Theorems.hex_83.hex_2b.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block05
import Theorems.hex_45.hex_2e.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block06
import Theorems.hex_11.hex_c2.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block07
import Theorems.hex_53.hex_22.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block08
import Theorems.hex_ad.hex_01.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block09
import Theorems.hex_6a.hex_4a.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block10
import Theorems.hex_a1.hex_d1.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block11
import Theorems.hex_3b.hex_f9.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block12
import Theorems.hex_a0.hex_82.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block13
import Theorems.hex_91.hex_3b.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block14
import Theorems.hex_21.hex_9e.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block15
import Theorems.hex_04.hex_a4.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block16
import Theorems.hex_5a.hex_f5.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block17
import Theorems.hex_68.hex_26.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block18
import Theorems.hex_3e.hex_2c.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block19
import Theorems.hex_4d.hex_47.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block20
import Theorems.hex_fa.hex_c9.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block21
import Theorems.hex_7d.hex_b5.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block22
import Theorems.hex_8c.hex_6d.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block23
import Theorems.hex_ef.hex_60.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block24
import Theorems.hex_7c.hex_82.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block25
import Theorems.hex_ef.hex_46.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block26
import Theorems.hex_03.hex_ae.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block27
import Theorems.hex_89.hex_8a.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block28
import Theorems.hex_68.hex_c9.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block29
import Theorems.hex_4b.hex_99.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block30
import Theorems.hex_b8.hex_4b.Thm_TaoFivePrimes_rh_batch01_height_moment_arithmetic_block31
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1000000
namespace RHBatch01AllMomentArithmetic
noncomputable def wordRow (b c : Nat) : List Nat := (((RHBatch01AllMomentWords.blocks[b]?).getD [])[c]?).getD []
lemma moment_words (b c j q : Nat) (hb:b<32) (hc:c<32) (hj:j<16) (hq:q<26) :
    RHHighFFTArithmeticBase.decode (((wordRow b c)[j]?).getD 0) q=
      RHBatch01MomentArithmetic.moment (512*b+16*c+j) (RHBatch01GammaArithmetic.compute (512*b+16*c+j)) q := by
  interval_cases b
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block00 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block01 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block02 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block03 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block04 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block05 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block06 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block07 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block08 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block09 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block10 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block11 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block12 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block13 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block14 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block15 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block16 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block17 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block18 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block19 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block20 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block21 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block22 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block23 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block24 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block25 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block26 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block27 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block28 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block29 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block30 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
  · have h:=(TaoFivePrimes.rh_batch01_height_moment_arithmetic_block31 c hc j hj q hq).symm
    simpa only [wordRow,RHBatch01AllMomentWords.blocks,RHHighFFTArithmeticBase.decode,RHHighFFTArithmeticBase.fieldBase,
      RHHighFFTArithmeticBase.bias,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.mul_comm] using h
end RHBatch01AllMomentArithmetic
theorem solution :
 ∀ i:Nat,i<16384 → ∀ k:Nat,k<26 →
 RHHighFFTArithmeticBase.decode (RHBatch01AllMomentWords.word i) k=
 RHBatch01MomentArithmetic.moment i (RHBatch01GammaArithmetic.compute i) k := by
 intro i hi k hk
 let b:=i/512
 let c:=i%512/16
 let j:=i%16
 have h:=RHBatch01AllMomentArithmetic.moment_words b c j k (by dsimp [b];omega) (by dsimp [c];omega) (by dsimp [j];omega) hk
 have he:512*b+16*c+j=i:=by dsimp [b,c,j];omega
 rw [he] at h
 exact h
#print axioms solution
