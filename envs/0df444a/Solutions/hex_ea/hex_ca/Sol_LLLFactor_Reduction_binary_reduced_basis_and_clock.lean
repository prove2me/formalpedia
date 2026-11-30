-- Prove2me | solution 1 for LLLFactor.Reduction.binary_reduced_basis_and_clock
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T18:43:03.531842+00:00
-- url     : https://prove2.me/submissions/6a83f4b8-41fc-4234-94a7-7247085f9d07

import Mathlib.Data.Nat.Bits
import Mathlib.Tactic
import Definitions.hex_d0.hex_bb.Def_EdgeSublinearMWIS_Main_Encoding
import Mathlib.Data.Nat.Digits.Lemmas
import Definitions.hex_26.hex_75.Def_OAIThreeMachineSched02
import Theorems.hex_80.hex_aa.Thm_EdgeSublinearMWIS_Main_realizer_native_program
import Definitions.hex_ab.hex_f3.Def_EdgeSublinearMWIS_Main_WeightedExecution
import Definitions.hex_32.hex_ea.Def_EdgeSublinearMWIS_Main_WeightedReduction
import Definitions.hex_09.hex_c0.Def_LLLFactor_RedBasis_Setting
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Size
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_21.hex_05.Def_LLLFactor_Reduction_Algorithm
import Theorems.hex_2b.hex_49.Thm_LLLFactor_Reduction_gram_eq_prod_gs
import Theorems.hex_ba.hex_0c.Thm_LLLFactor_Reduction_potD_case1_lt
import Theorems.hex_7d.hex_1d.Thm_LinearOptimization_lp_vertex_extreme_bfs_equiv
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib
import Theorems.hex_79.hex_f4.Thm_LLLFactor_Reduction_step_preserves_basis
import Theorems.hex_69.hex_d8.Thm_LLLFactor_Reduction_case2_count_le
import Definitions.hex_bd.hex_4c.Def_EdgeSublinearMWIS_Main_Ellipsoid
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Definitions.hex_37.hex_1d.Def_EdgeSublinearMWIS_Main_RationalEllipsoids
import Definitions.hex_f4.hex_9b.Def_EdgeSublinearMWIS_Main_BinaryOracleImplementation
import Theorems.hex_cc.hex_bd.Thm_EdgeSublinearMWIS_Main_lll_size_reduction_bit_clock
import Theorems.hex_8e.hex_2e.Thm_EdgeSublinearMWIS_Main_rounded_ellipsoid_estimates
import Theorems.hex_b4.hex_d7.Thm_EdgeSublinearMWIS_Main_integer_lll_bit_clock

/-! Used for bounded integer feasibility. Arithmetic and binary LLL infrastructure adapted from the Apache-2.0 Prove2Me proofs of EdgeSublinearMWIS.Main.integer_lll_bit_clock and EdgeSublinearMWIS.Main.rounded_ellipsoid_estimates. -/

section
section
open Matrix EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.GLS
open Cast EllipsoidRounding EllipsoidSequence EllipsoidStateSize
namespace EdgeSublinearMWIS.Main.GLS.EllipsoidSequence
end EdgeSublinearMWIS.Main.GLS.EllipsoidSequence

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidSequence
end EdgeSublinearMWIS.Main.GLS.EllipsoidSequence

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidSequence
end EdgeSublinearMWIS.Main.GLS.EllipsoidSequence

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidStateSize
end EdgeSublinearMWIS.Main.GLS.EllipsoidStateSize

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidStateSize
end EdgeSublinearMWIS.Main.GLS.EllipsoidStateSize

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidStateSize
end EdgeSublinearMWIS.Main.GLS.EllipsoidStateSize

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidStateSize
end EdgeSublinearMWIS.Main.GLS.EllipsoidStateSize

namespace EdgeSublinearMWIS.Main.RawStack
open LLLFactor.RedBasis LLLFactor.Reduction OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds EdgeSublinearMWIS.Main.LLLBounds
end EdgeSublinearMWIS.Main.RawStack
end

-- Solutions.RawBinary
noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.BinaryAdder
noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open RawStack

end EdgeSublinearMWIS.Main.BinaryAdder
end


-- Solutions.BinaryTrim
noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem value_lt (L : List Bool) : value L<2^L.length := by
   induction L with
   | nil => simp [value]
   | cons b L ih => cases b <;> simp [value,pow_succ] <;> omega

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.BinarySubtract
noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinarySubtract
open RawStack

theorem bit_balance (a b c : Bool) :
     a.toNat+2*((!a && (b || c)) || (b && c)).toNat=b.toNat+c.toNat+(xor (xor a b) c).toNat := by
   cases a <;> cases b <;> cases c <;> decide

theorem step_potential (s : State) : potential (step s)=potential s := by
   rcases s with ⟨A,B,c,R⟩
   have ha := BinaryAdder.value_head_tail A
   have hb := BinaryAdder.value_head_tail B
   have hf := bit_balance (A.headD false) (B.headD false) c
   have haZ : (value A:ℤ)=(A.headD false).toNat+2*(value A.tail:ℤ) := by exact_mod_cast ha
   have hbZ : (value B:ℤ)=(B.headD false).toNat+2*(value B.tail:ℤ) := by exact_mod_cast hb
   have hfZ : ((A.headD false).toNat:ℤ)+2*((!A.headD false && (B.headD false || c)) || (B.headD false && c)).toNat=
       (B.headD false).toNat+c.toNat+(xor (xor (A.headD false) (B.headD false)) c).toNat := by exact_mod_cast hf
   simp only [potential,step,List.reverse_cons,BinaryAdder.value_append,List.length_reverse,List.length_cons,pow_succ,value,Nat.mul_zero,Nat.add_zero]
   push_cast
   rw [haZ,hbZ]
   have hh := congrArg (fun z : ℤ => (2:ℤ)^R.length*z) hfZ
   nlinarith only [hh]

 theorem iter_potential (s : State) (t : ℕ) : potential (step^[t] s)=potential s := by
   induction t with
   | zero => rfl
   | succ t ih => rw [Function.iterate_succ_apply']; exact (step_potential _).trans ih

 theorem iter_lists (s : State) (t : ℕ) :
     (step^[t] s).1=s.1.drop t ∧ (step^[t] s).2.1=s.2.1.drop t ∧
       (step^[t] s).2.2.2.length=s.2.2.2.length+t := by
   induction t with
   | zero => simp
   | succ t ih =>
     rw [Function.iterate_succ_apply']
     simp only [step,ih.1,ih.2.1,ih.2.2,List.length_cons]
     exact ⟨List.tail_drop,List.tail_drop,by omega⟩

 theorem raw_balance (A B : List Bool) : value A+2^(A.length+B.length+1)*(raw A B).1.toNat=value B+value (raw A B).2 := by
   let n := A.length+B.length+1
   let s : State := (A,(B,(false,[])))
   let t := step^[n] s
   have hh := iter_potential s n
   have hl := iter_lists s n
   have hA : t.1=[] := by rw [hl.1]; exact List.drop_eq_nil_of_le (by dsimp [n,s]; omega)
   have hB : t.2.1=[] := by rw [hl.2.1]; exact List.drop_eq_nil_of_le (by dsimp [n,s]; omega)
   have hlen : t.2.2.2.length=n := by simpa only [s,List.length_nil,Nat.zero_add] using hl.2.2
   change potential t=potential s at hh
   dsimp only [potential] at hh
   rw [hA,hB,hlen] at hh
   dsimp only [s] at hh
   simp only [value,List.reverse_nil,List.length_nil,pow_zero,Bool.toNat_false,Int.ofNat_zero,zero_sub,mul_one] at hh
   have heq : (value A:ℤ)+(2:ℤ)^n*(t.2.2.1.toNat:ℤ)=(value B:ℤ)+(value t.2.2.2.reverse:ℤ) := by linarith only [hh]
   exact_mod_cast heq

 theorem raw_length (A B : List Bool) : (raw A B).2.length=A.length+B.length+1 := by
   have hh := (iter_lists (A,(B,(false,[]))) (A.length+B.length+1)).2.2
   simpa only [raw,List.length_reverse,List.length_nil,Nat.zero_add] using hh

 theorem less_iff (A B : List Bool) : less A B=true ↔ value A< value B := by
   have hb := raw_balance A B
   have hl := value_lt (raw A B).2
   rw [raw_length] at hl
   unfold less
   cases h : (raw A B).1 <;> simp only [h,Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.mul_one,Nat.add_zero] at hb ⊢ <;> simp only [Bool.false_eq_true,false_iff,true_iff] <;> omega

 theorem difference_value (A B : List Bool) : value (difference A B)=value A-value B := by
   unfold difference
   by_cases h : (raw A B).1=true
   · rw [if_pos h]
     have hh := (less_iff A B).mp h
     simp [value,Nat.sub_eq_zero_of_le hh.le]
   · have hb := raw_balance A B
     have hf : (raw A B).1=false := Bool.eq_false_iff.mpr h
     rw [hf,Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at hb
     rw [if_neg h,trim_value]
     omega

end EdgeSublinearMWIS.Main.BinarySubtract
end


-- Solutions.BinaryMultiply
noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem multiply_fold_value (A B S : List Bool) :
     value (B.foldl (fun s b => multiplyStep (b,s)) (A,S)).2=value S+value A*value B := by
   induction B generalizing A S with
   | nil => simp [value]
   | cons b B ih =>
     rw [List.foldl_cons]
     change value (B.foldl _ (false::A,if b then trim (BinaryAdder.word S A) else S)).2=_
     rw [ih]
     cases b <;> simp only [Bool.false_eq_true,if_false,if_true,trim_value,BinaryAdder.word_value,value,Bool.toNat_false,Bool.toNat_true] <;> ring

 theorem multiply_value (A B : List Bool) : value (multiply A B)=value A*value B := by
   rw [multiply,trim_value,multiply_fold_value]
   simp [value]

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.BinaryDivision
noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem divideStep_base (b : Bool) (B R Q : List Bool) : (divideStep (b,(B,(R,Q)))).1=B := by
   dsimp only [divideStep]
   split_ifs <;> rfl

 theorem divideStep_balance (b : Bool) (B R Q : List Bool) :
     value (divideStep (b,(B,(R,Q)))).2.1+value B*value (divideStep (b,(B,(R,Q)))).2.2=
       b.toNat+2*(value R+value B*value Q) := by
   unfold divideStep
   by_cases h : BinarySubtract.less (b::R) B=true
   · rw [if_pos h]
     rw [trim_value]
     have hb := (BinarySubtract.less_iff _ _).mp h
     simp only [value,Bool.toNat_false]
     ring
   · rw [if_neg h]
     rw [BinarySubtract.difference_value]
     have hb : value B≤ value (b::R) := by
       exact Nat.le_of_not_gt (fun hh => h ((BinarySubtract.less_iff _ _).mpr hh))
     have he := Nat.sub_add_cancel hb
     simp only [value,Bool.toNat_true] at he ⊢
     nlinarith only [he]

 theorem divideStep_remainder (b : Bool) (B R Q : List Bool) (hB : 0< value B) (hR : value R< value B) :
     value (divideStep (b,(B,(R,Q)))).2.1< value B := by
   unfold divideStep
   by_cases h : BinarySubtract.less (b::R) B=true
   · rw [if_pos h]
     rw [trim_value]
     exact (BinarySubtract.less_iff _ _).mp h
   · rw [if_neg h,BinarySubtract.difference_value]
     have hb : value B≤ value (b::R) := Nat.le_of_not_gt (fun hh => h ((BinarySubtract.less_iff _ _).mpr hh))
     have hbit : b.toNat≤1 := by cases b <;> decide
     simp only [value] at hb ⊢
     omega

 theorem divide_fold_balance (L B R Q : List Bool) :
     let s := L.foldl (fun s b => divideStep (b,s)) (B,(R,Q))
     value s.2.1+value B*value s.2.2=value L.reverse+2^L.length*(value R+value B*value Q) := by
   induction L generalizing R Q with
   | nil => simp [value]
   | cons b L ih =>
     dsimp only
     rw [List.foldl_cons]
     have hbase := divideStep_base b B R Q
     have hstep := divideStep_balance b B R Q
     generalize he : divideStep (b,(B,(R,Q)))=s at *
     rcases s with ⟨B',R',Q'⟩
     dsimp only at hbase hstep
     subst B'
     have hh := ih R' Q'
     dsimp only at hh
     rw [hh,List.reverse_cons,BinaryAdder.value_append]
     simp only [value,List.length_reverse,List.length_cons,pow_succ,Nat.mul_zero,Nat.add_zero]
     rw [hstep]
     ring

 theorem divide_fold_remainder (L B R Q : List Bool) (hB : 0< value B) (hR : value R< value B) :
     value (L.foldl (fun s b => divideStep (b,s)) (B,(R,Q))).2.1< value B := by
   induction L generalizing R Q with
   | nil => exact hR
   | cons b L ih =>
     rw [List.foldl_cons]
     have hbase := divideStep_base b B R Q
     have hstep := divideStep_remainder b B R Q hB hR
     generalize he : divideStep (b,(B,(R,Q)))=s at *
     rcases s with ⟨B',R',Q'⟩
     dsimp only at hbase hstep
     subst B'
     exact ih R' Q' hstep

 theorem divide_value (A B : List Bool) (hB : 0< value B) :
     value (divide A B).1=value A/value B ∧ value (divide A B).2=value A%value B := by
   have hb := divide_fold_balance A.reverse B [] []
   have hr := divide_fold_remainder A.reverse B [] [] hB (by simpa only [value] using hB)
   dsimp only at hb
   simp only [List.reverse_reverse,value,Nat.mul_zero,Nat.add_zero] at hb
   have he := (Nat.div_mod_unique hB).mpr ⟨hb,hr⟩
   dsimp only [divide]
   simp only [trim_value]
   exact ⟨he.1.symm,he.2.symm⟩

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.EuclidBound
noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryEuclid

theorem mod_mod_half (b r : ℕ) (hr : 0< r) (hrb : r< b) : 2*(b%r)< b := by
   by_cases h : 2*r≤ b
   · have hm := Nat.mod_lt b hr
     omega
   · have hb : r≤ b := by omega
     have hsmall : b-r< r := by omega
     have he : b%r=b-r := by rw [Nat.mod_eq_sub_mod hb,Nat.mod_eq_of_lt hsmall]
     rw [he]
     omega

 theorem two_step (a b L : ℕ) (hb : b<2^(L+1)) : (step^[2] (a,b)).2<2^L := by
   by_cases hb0 : b=0
   · simp [step,hb0]
   · have hbpos : 0< b := by omega
     by_cases hr0 : a%b=0
     · simp [Function.iterate_succ_apply,step,hb0,hr0]
     · have hr : 0< a%b := by omega
       have hrb := Nat.mod_lt a hbpos
       have hh := mod_mod_half b (a%b) hr hrb
       simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,step,hb0,if_false,hr0]
       rw [pow_succ] at hb
       omega

 theorem terminates (a b L : ℕ) (hb : b<2^L) : (step^[2*L] (a,b)).2=0 := by
   induction L generalizing a b with
   | zero =>
     simp only [pow_zero] at hb
     have hb0 : b=0 := by omega
     simpa using hb0
   | succ L ih =>
     have hh := two_step a b L hb
     have ht := ih (step^[2] (a,b)).1 (step^[2] (a,b)).2 hh
     rw [Nat.mul_succ,Function.iterate_add_apply]
     exact ht

 theorem gcd_step (s : ℕ×ℕ) : (step s).1.gcd (step s).2=s.1.gcd s.2 := by
   rcases s with ⟨a,b⟩
   by_cases hb : b=0
   · simp [step,hb]
   · simp only [step,hb,if_false]
     rw [Nat.gcd_comm b (a%b),← Nat.gcd_rec b a,Nat.gcd_comm]

 theorem gcd_iter (s : ℕ×ℕ) (t : ℕ) : (step^[t] s).1.gcd (step^[t] s).2=s.1.gcd s.2 := by
   induction t with
   | zero => rfl
   | succ t ih => rw [Function.iterate_succ_apply']; exact (gcd_step _).trans ih

end EdgeSublinearMWIS.Main.BinaryEuclid
end


-- Solutions.BinaryGcd
noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack
namespace BinaryGcd

theorem divide_canonical (A B : List Bool) : trim (divide A B).1=(divide A B).1 ∧
     trim (divide A B).2=(divide A B).2 := ⟨trim_idem _,trim_idem _⟩

 theorem canonical_step (s : List Bool×List Bool) (hA : trim s.1=s.1) (hB : trim s.2=s.2) :
     trim (step s).1=(step s).1 ∧ trim (step s).2=(step s).2 := by
   unfold step
   split_ifs
   · exact ⟨hA,hB⟩
   · exact ⟨hB,(divide_canonical _ _).2⟩

 theorem canonical_iter (s : List Bool×List Bool) (hA : trim s.1=s.1) (hB : trim s.2=s.2) (t : ℕ) :
     trim (step^[t] s).1=(step^[t] s).1 ∧ trim (step^[t] s).2=(step^[t] s).2 := by
   induction t with
   | zero => exact ⟨hA,hB⟩
   | succ t ih => rw [Function.iterate_succ_apply']; exact canonical_step _ ih.1 ih.2

theorem values_step (s : List Bool×List Bool) (hB : trim s.2=s.2) :
     (value (step s).1,value (step s).2)=BinaryEuclid.step (value s.1,value s.2) := by
   by_cases hb : s.2=[]
   · simp [step,hb,value,BinaryEuclid.step]
   · have hp := value_positive s.2 hB hb
     have he := (divide_value s.1 s.2 hp).2
     simp only [step,hb,if_false,BinaryEuclid.step,ne_of_gt hp,he]

 theorem values_iter (s : List Bool×List Bool) (hA : trim s.1=s.1) (hB : trim s.2=s.2) (t : ℕ) :
     (value (step^[t] s).1,value (step^[t] s).2)=BinaryEuclid.step^[t] (value s.1,value s.2) := by
   induction t with
   | zero => rfl
   | succ t ih =>
     rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
     rw [values_step _ (canonical_iter s hA hB t).2,ih]

 theorem run_second (A B : List Bool) : (run A B).2=[] := by
   have hc := (canonical_iter (trim A,trim B) (trim_idem A) (trim_idem B) (2*B.length)).2
   have hv := values_iter (trim A,trim B) (trim_idem A) (trim_idem B) (2*B.length)
   have ht := BinaryEuclid.terminates (value (trim A)) (value (trim B)) B.length (by rw [trim_value]; exact value_lt B)
   have hz : value (run A B).2=0 := by
     exact (congrArg Prod.snd hv).trans ht
   by_contra hn
   exact (ne_of_gt (value_positive _ hc hn)) hz

 theorem gcd_value (A B : List Bool) : value (gcd A B)=(value A).gcd (value B) := by
   have hv := values_iter (trim A,trim B) (trim_idem A) (trim_idem B) (2*B.length)
   have hg := BinaryEuclid.gcd_iter (value (trim A),value (trim B)) (2*B.length)
   have hv1 := congrArg Prod.fst hv
   have hv2 := congrArg Prod.snd hv
   change value (run A B).1=_ at hv1
   change value (run A B).2=_ at hv2
   rw [← hv1,← hv2,run_second,value,Nat.gcd_zero_right,trim_value,trim_value] at hg
   exact hg

end BinaryGcd
end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.BinaryCanonical
noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem value_natBits (n : ℕ) : value (natBits n)=n := by
   rw [natBits_eq_bits]
   induction n using Nat.binaryRecFromOne with
   | zero => simp [Nat.zero_bits,value]
   | one => simp [Nat.one_bits,value]
   | bit b n hn ih =>
     rw [Nat.bits_append_bit n b (fun h => False.elim (hn h))]
     cases b <;> simp [value,ih,Nat.bit] <;> omega

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.RealizerLinear
noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.AdderStepBound
noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.BinaryAdder
end


-- Solutions.WordLengthBound
noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler

end EdgeSublinearMWIS.Main.BinaryAdder
end


-- Solutions.AdderRuntime
noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.BinaryAdder
end


-- Solutions.AdderTotalRuntime
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.BinaryAdder
end


-- Solutions.BinaryTrimRealizer
noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.TrimRuntime
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.RealizerPolynomial
noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.BinaryArithmeticPolynomial
noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.PolynomialIterate
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.BinarySubtractRealizer
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.BinarySubtract
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.BinarySubtract
end


-- Solutions.SubtractPolynomial
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.BinarySubtract
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.BinarySubtract
end


-- Solutions.BinaryDivisionRealizer
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.FoldPrefixBound
noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β : Type} [Coding α] [Coding β]

end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.BitFoldEnvelope
noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {β : Type} [Coding β]

end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.DivisionRuntime
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.PolynomialIterateBounded
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.BinaryGcdRealizer
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack.BinaryGcd
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack.BinaryGcd
end


-- Solutions.BinaryRational
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem normalizeWords_values (A B : List Bool) (hB : 0< value B) :
     value (normalizeWords A B).1=value A/(value A).gcd (value B) ∧
     value (normalizeWords A B).2=value B/(value A).gcd (value B) := by
   have hD : 0< value (BinaryGcd.gcd A B) := by rw [BinaryGcd.gcd_value]; exact Nat.gcd_pos_of_pos_right _ hB
   exact ⟨(divide_value A _ hD).1.trans (by rw [BinaryGcd.gcd_value]),
     (divide_value B _ hD).1.trans (by rw [BinaryGcd.gcd_value])⟩

 theorem normalizeWords_canonical (A B : List Bool) :
     trim (normalizeWords A B).1=(normalizeWords A B).1 ∧ trim (normalizeWords A B).2=(normalizeWords A B).2 :=
   ⟨trim_idem _,trim_idem _⟩

theorem signedValue_natAbs (b : Bool) (A : List Bool) : (signedValue b A).natAbs=value A := by
   cases b <;> simp [signedValue]

 theorem normalized_rat_num_den (z : ℤ) (d : ℕ) (hd : 0< d) :
     ((z : ℚ)/d).num.natAbs=z.natAbs/(z.natAbs.gcd d) ∧
     ((z : ℚ)/d).den=d/(z.natAbs.gcd d) := by
   have he : (z : ℚ)/(d : ℚ)=Rat.normalize z d (by omega) := by
     rw [Rat.normalize_eq_mkRat,Rat.mkRat_eq_divInt,Rat.divInt_eq_div]
     norm_cast
   rw [he,Rat.num_normalize,Rat.den_normalize]
   constructor
   · rw [Int.natAbs_ediv_of_dvd]
     · simp
     · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
   · rfl

 theorem normalizeWords_rat (b : Bool) (A B : List Bool) (hB : 0< value B) :
     (normalizeWords A B).1=natBits (((signedValue b A : ℚ)/value B).num.natAbs) ∧
     (normalizeWords A B).2=natBits (((signedValue b A : ℚ)/value B).den) := by
   have hv := normalizeWords_values A B hB
   have hr := normalized_rat_num_den (signedValue b A) (value B) hB
   rw [signedValue_natAbs] at hr
   have hc := normalizeWords_canonical A B
   constructor
   · rw [canonical_eq_natBits _ hc.1,hv.1,← hr.1]
   · rw [canonical_eq_natBits _ hc.2,hv.2,← hr.2]

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.BinaryListCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.SerializeRational
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem rational_sign (b : Bool) (A B : List Bool) (hB : 0< value B) :
     rationalSign (b,(A,B))=decide ((((signedValue b A : ℚ)/value B).num)<0) := by
   have hv : (trim A).isEmpty=false ↔ 0< value A := by
     constructor
     · intro h
       have hn : trim A≠[] := by intro he; simp [he] at h
       have hh := BinaryGcd.value_positive (trim A) (trim_idem A) hn
       rwa [trim_value] at hh
     · intro h
       cases he : trim A with
       | nil => have hh := trim_value A; rw [he] at hh; simp [value] at hh; omega
       | cons a L => rfl
   have hneg : (((signedValue b A : ℚ)/value B).num<0) ↔ b=true ∧ 0< value A := by
     have hp : (0 : ℚ)< value B := by exact_mod_cast hB
     rw [Rat.num_neg,div_neg_iff]
     cases b <;> simp [signedValue,hp,not_lt_of_gt hp]
   cases b <;> cases he : (trim A).isEmpty <;> simp_all [rationalSign]

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.WordParser
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem readWord_prefix (A rest : List Bool) : readWord (prefixBits A++rest)=(A,rest) := by
   have hk : ((prefixBits A++rest).takeWhile id).length=A.length := by
     simp only [prefixBits,List.append_assoc]
     have h (n : ℕ) : ((List.replicate n true++false::(A++rest)).takeWhile id).length=n := by
       induction n with
       | zero => simp
       | succ n ih => simpa using congrArg Nat.succ ih
     exact h A.length
   dsimp only [readWord]
   rw [hk]
   have hd : (prefixBits A++rest).drop (A.length+1)=A++rest := by
     simp only [prefixBits,List.append_assoc]
     rw [← List.drop_drop,List.drop_left' (by simp)]
     rfl
   rw [hd]
   simp only [splitWord,List.take_left,List.drop_left]

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.ConstantCode
noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β : Type} [Coding α] [Coding β]

end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.LeadingParser
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 
end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.ReadWordCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.ReadRational
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem readRational_prefix (b : Bool) (A B rest : List Bool) :
     readRational (b::(prefixBits A++prefixBits B++rest))=((b,(A,B)),rest) := by
   simp only [readRational,List.tail_cons,List.headD_cons,List.append_assoc,readWord_prefix]

 theorem readRational_code (q : RationalCode) (rest : List Bool) :
     readRational (q.bits++rest)=((decide (q.numerator<0),(natBits q.numerator.natAbs,natBits q.denominator)),rest) := by
   have he : q.bits++rest=decide (q.numerator<0)::
       (prefixBits (natBits q.numerator.natAbs)++prefixBits (natBits q.denominator)++rest) := by
     simp only [RationalCode.bits,encodeInt,prefix_natBits,List.singleton_append,List.cons_append,List.append_assoc,List.nil_append]
   rw [he,readRational_prefix]

 theorem signedValue_encode (z : ℤ) : signedValue (decide (z<0)) (natBits z.natAbs)=z := by
   cases z <;> simp [signedValue,value_natBits] <;> omega

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.CappedBinary
noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem capFold_value (L : List Bool) (v c : ℕ) (hv : v≤ c) :
     (L.foldl (fun s b => capStep (b,s)) (v,c)).1=min c (value L.reverse+2^L.length*v) := by
   induction L generalizing v with
   | nil => simp only [List.foldl_nil,List.reverse_nil,value,List.length_nil,pow_zero,Nat.one_mul,Nat.zero_add,Nat.min_eq_right hv]
   | cons b L ih =>
     rw [List.foldl_cons]
     change (L.foldl (fun s b => capStep (b,s)) (min c (2*v+b.toNat),c)).1=_
     rw [ih _ (Nat.min_le_left _ _),List.reverse_cons,BinaryAdder.value_append]
     simp only [value,List.length_reverse,List.length_cons,pow_succ,Nat.mul_zero,Nat.add_zero]
     have h (X P v c : ℕ) (hP : 1≤ P) : min c (X+P*min c v)=min c (X+P*v) := by
       by_cases hh : v≤ c
       · rw [Nat.min_eq_right hh]
       · have hc : c≤ v := by omega
         rw [Nat.min_eq_left hc,Nat.min_eq_left (by nlinarith),Nat.min_eq_left (by nlinarith)]
     rw [h _ _ _ _ (one_le_pow₀ (by omega : 1≤2))]
     congr 1
     ring

 
 theorem cappedValue_eq (A : List Bool) (c : ℕ) : cappedValue A c=min c (value A) := by
   have hh := capFold_value A.reverse 0 c (by omega)
   simpa only [cappedValue,List.reverse_reverse,Nat.mul_zero,Nat.add_zero] using hh

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.CappedBinaryRealizer
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 
end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.NaturalBinaryCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.ReadNatural
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem readWord_encoded (n : ℕ) (rest : List Bool) : readWord (encodeNat n++rest)=(natBits n,rest) := by
   rw [← prefix_natBits,readWord_prefix]
 theorem readNatural_encoded (n : ℕ) (rest : List Bool) (h : n≤(encodeNat n++rest).length+1) :
     readNatural (encodeNat n++rest)=(n,rest) := by
   dsimp only [readNatural]
   rw [readWord_encoded,cappedValue_eq,value_natBits,Nat.min_eq_right h]

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.RationalBatch
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack

namespace EdgeSublinearMWIS.Main.RawStack
 
 theorem batchStep_codes (qs : List RationalCode) (rest : List Bool) (acc : List SignedWords) :
     batchStep^[qs.length] (qs.flatMap RationalCode.bits++rest,acc)=
       (rest,(qs.map codeWords).reverse++acc) := by
   induction qs generalizing acc with
   | nil => simp
   | cons q qs ih =>
     rw [List.length_cons,Function.iterate_succ_apply]
     simp only [List.flatMap_cons,List.append_assoc,batchStep,readRational_code]
     rw [ih,List.map_cons,List.reverse_cons]
     simp only [List.append_assoc,List.singleton_append,codeWords]
 theorem readMany_codes (qs : List RationalCode) (rest : List Bool) :
     readMany qs.length (qs.flatMap RationalCode.bits++rest)=(qs.map codeWords,rest) := by
   dsimp only [readMany]
   rw [batchStep_codes]
   simp
end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.PolynomialIterateGrowth
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.PolynomialMap
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.MultiplyRuntime
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.MultiplyTotalRuntime
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.FractionCompare
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem fractionLE_correct (s t : FractionWords) (hs : 0< value s.2) (ht : 0< value t.2) :
     fractionLE (s,t)=true ↔ fractionValue s≤ fractionValue t := by
   have hdiv : fractionValue s≤ fractionValue t ↔ value s.1*value t.2≤ value t.1*value s.2 := by
     dsimp only [fractionValue]
     rw [div_le_div_iff₀ (by exact_mod_cast hs : (0 : ℚ)< value s.2) (by exact_mod_cast ht : (0 : ℚ)< value t.2)]
     norm_cast
   have hc := BinarySubtract.less_iff (multiply t.1 s.2) (multiply s.1 t.2)
   rw [multiply_value,multiply_value] at hc
   rw [hdiv]
   dsimp only [fractionLE]
   cases h : BinarySubtract.less (multiply t.1 s.2) (multiply s.1 t.2) <;> simp_all <;> omega

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.PolynomialFoldSelect
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.ListPolynomial
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.PolynomialFoldBounded
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β : Type} [Coding α] [Coding β]

end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.ListFlattenRepeat
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.RangePolynomial
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RawStack

end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.FilterPolynomial
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α γ : Type} [Coding α] [Coding γ]

 
end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.ListAccessCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RawStack
variable {α : Type} [Coding α]

 
end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.AdjacencyTableCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack

namespace EdgeSublinearMWIS.Main.RawStack
 
end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.ProjectionCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.FiniteArrayCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.CoordinateArrayCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 
end EdgeSublinearMWIS.Main.RawStack

namespace EdgeSublinearMWIS.Main.RawStack
 
end EdgeSublinearMWIS.Main.RawStack

namespace EdgeSublinearMWIS.Main.RawStack
 
 
end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.FractionAddition
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 
 theorem sumWords_value (A B : List Bool) : value (sumWords A B)=value A+value B := by
   rw [sumWords,trim_value,BinaryAdder.word_value]
end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.SignedSumCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.SignedSumMath
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem signedNumeratorSum_value (s : SignedPairWords) :
     signedValue (signedNumeratorSum s).1 (signedNumeratorSum s).2=
       signedValue s.1.1 s.2.1+signedValue s.1.2 s.2.2 := by
   rcases s with ⟨⟨a,b⟩,L,R⟩
   have hless : BinarySubtract.less L R=decide (value L< value R) := by
     apply Bool.eq_iff_iff.mpr
     simpa only [decide_eq_true_eq] using BinarySubtract.less_iff L R
   cases a <;> cases b <;> by_cases h : value L< value R <;>
     simp [signedNumeratorSum,signedValue,hless,h,sumWords_value,BinarySubtract.difference_value] <;> omega
 theorem signedValue_multiply (a : Bool) (L D : List Bool) :
     signedValue a (multiply L D)=signedValue a L*(value D:ℤ) := by
   cases a <;> simp [signedValue,multiply_value] <;> ring
 
 theorem signedFractionValue_code (q : RationalCode) : signedFractionValue (codeWords q)=q.value := by
   simp only [signedFractionValue,codeWords,signedValue_encode,value_natBits,RationalCode.value]
 theorem signedSumNumerator_value (s : SignedWords×SignedWords) :
     signedValue (signedSumNumerator s).1 (signedSumNumerator s).2=
       signedValue s.1.1 s.1.2.1*(value s.2.2.2:ℤ)+signedValue s.2.1 s.2.2.1*(value s.1.2.2:ℤ) := by
   rw [signedSumNumerator,signedNumeratorSum_value,signedValue_multiply,signedValue_multiply]
 theorem signedFractionAdd_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     0< value (signedFractionAdd (a,b)).2.2 := by
   change 0< value (multiply a.2.2 b.2.2)
   rw [multiply_value]
   exact Nat.mul_pos ha hb
 theorem signedFractionAdd_value (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     signedFractionValue (signedFractionAdd (a,b))=signedFractionValue a+signedFractionValue b := by
   have hA : (value a.2.2:ℚ)≠0 := by exact_mod_cast ha.ne'
   have hB : (value b.2.2:ℚ)≠0 := by exact_mod_cast hb.ne'
   unfold signedFractionAdd signedFractionValue
   rw [signedSumNumerator_value,multiply_value]
   push_cast
   field_simp
   <;> ring
end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.SignedProductCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem signedFractionNeg_value (s : SignedWords) : signedFractionValue (signedFractionNeg s)= -signedFractionValue s := by
   rcases s with ⟨b,N,D⟩
   cases b <;> simp [signedFractionValue,signedFractionNeg,signedValue] <;> ring
 theorem signedFractionMul_value (a b : SignedWords) : signedFractionValue (signedFractionMul (a,b))=signedFractionValue a*signedFractionValue b := by
   rcases a with ⟨sa,na,da⟩
   rcases b with ⟨sb,nb,db⟩
   cases sa <;> cases sb <;> simp [signedFractionMul,signedFractionValue,signedValue,multiply_value] <;> ring
 theorem signedFractionDiv_value (a b : SignedWords) : signedFractionValue (signedFractionDiv (a,b))=signedFractionValue a/signedFractionValue b := by
   rcases a with ⟨sa,na,da⟩
   rcases b with ⟨sb,nb,db⟩
   cases sa <;> cases sb <;> simp [signedFractionDiv,signedFractionValue,signedValue,multiply_value,
     div_eq_mul_inv,mul_inv_rev,inv_inv] <;> ring
 theorem signedFractionMul_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     0< value (signedFractionMul (a,b)).2.2 := by
   change 0< value (multiply a.2.2 b.2.2)
   rw [multiply_value]
   exact Nat.mul_pos ha hb
 theorem signedFractionDiv_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.1) :
     0< value (signedFractionDiv (a,b)).2.2 := by
   change 0< value (multiply b.2.1 a.2.2)
   rw [multiply_value]
   exact Nat.mul_pos hb ha
end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.SignedNormalize
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem signedReduced_canonical (s : SignedWords) (hd : 0< value s.2.2) :
     signedReduced s=(decide ((signedFractionValue s).num<0),
       (natBits (signedFractionValue s).num.natAbs,natBits (signedFractionValue s).den)) := by
   rcases s with ⟨b,N,D⟩
   have hn := normalizeWords_rat b N D hd
   dsimp only [signedReduced,signedFractionValue,Prod.fst,Prod.snd]
   exact Prod.ext (rational_sign b N D hd) (Prod.ext hn.1 hn.2)
 theorem signedReduced_denpos (s : SignedWords) (hd : 0< value s.2.2) :
     0< value (signedReduced s).2.2 := by
   rw [signedReduced_canonical s hd]
   simpa only [value_natBits] using (signedFractionValue s).den_pos
 theorem signedReduced_value (s : SignedWords) (hd : 0< value s.2.2) :
     signedFractionValue (signedReduced s)=signedFractionValue s := by
   rw [signedReduced_canonical s hd]
   let q := signedFractionValue s
   change (signedValue (decide (q.num<0)) (natBits q.num.natAbs):ℚ)/value (natBits q.den)=q
   rw [signedValue_encode,value_natBits]
   exact Rat.num_div_den q
 
 
 theorem canonicalAdd_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     0< value (canonicalAdd (a,b)).2.2 := signedReduced_denpos _ (signedFractionAdd_denpos a b ha hb)
 theorem canonicalAdd_value (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     signedFractionValue (canonicalAdd (a,b))=signedFractionValue a+signedFractionValue b := by
   rw [canonicalAdd,signedReduced_value _ (signedFractionAdd_denpos a b ha hb),signedFractionAdd_value a b ha hb]
 
 
 theorem canonicalMul_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     0< value (canonicalMul (a,b)).2.2 := signedReduced_denpos _ (signedFractionMul_denpos a b ha hb)
 theorem canonicalMul_value (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     signedFractionValue (canonicalMul (a,b))=signedFractionValue a*signedFractionValue b := by
   rw [canonicalMul,signedReduced_value _ (signedFractionMul_denpos a b ha hb),signedFractionMul_value]
 
 
 theorem canonicalDiv_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.1) :
     0< value (canonicalDiv (a,b)).2.2 := signedReduced_denpos _ (signedFractionDiv_denpos a b ha hb)
 theorem canonicalDiv_value (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.1) :
     signedFractionValue (canonicalDiv (a,b))=signedFractionValue a/signedFractionValue b := by
   rw [canonicalDiv,signedReduced_value _ (signedFractionDiv_denpos a b ha hb),signedFractionDiv_value]
end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.SignedNormalizeBounds
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.SignedVectorCode
noncomputable section

open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem zero_denpos : 0< value signedZero.2.2 := by decide
 theorem zero_value : signedFractionValue signedZero=0 := by
   norm_num [signedFractionValue,signedZero,signedValue,value]

 theorem signed_fold_sum (xs : SignedVector) (s : SignedWords)
     (hx : ∀ a∈xs,0< value a.2.2) (hs : 0< value s.2.2) :
     0< value (xs.foldl (fun a b => canonicalAdd (b,a)) s).2.2 ∧
     signedFractionValue (xs.foldl (fun a b => canonicalAdd (b,a)) s)=
       signedFractionValue s+(xs.map signedFractionValue).sum := by
   induction xs generalizing s with
   | nil => simpa using hs
   | cons a xs ih =>
     have ha := hx a (by simp)
     have hh := ih (canonicalAdd (a,s)) (fun b hb => hx b (by simp [hb])) (canonicalAdd_denpos a s ha hs)
     rw [List.foldl_cons]
     constructor
     · exact hh.1
     · rw [hh.2,canonicalAdd_value a s ha hs]
       simp only [List.map_cons,List.sum_cons]
       ring

 theorem vectorPairs_ofFn {n : ℕ} (a b : Fin n → SignedWords) :
     vectorPairs (List.ofFn a,List.ofFn b)=List.ofFn (fun i => (a i,b i)) := by
   apply List.ext_getElem
   · simp [vectorPairs]
   · intro j hj hk
     have hjn : j< n := by simpa using hk
     simp only [vectorPairs,List.getElem_map,List.getElem_range]
     rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem (by simpa using hjn)]
     rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem (by simpa using hjn)]
     simp

 theorem signedDot_ofFn {n : ℕ} (a b : Fin n → SignedWords)
     (ha : ∀ i,0< value (a i).2.2) (hb : ∀ i,0< value (b i).2.2) :
     0< value (signedDot (List.ofFn a,List.ofFn b)).2.2 ∧
     signedFractionValue (signedDot (List.ofFn a,List.ofFn b))=
       ∑ i, signedFractionValue (a i)*signedFractionValue (b i) := by
   have he : vectorProducts (List.ofFn a,List.ofFn b)=List.ofFn (fun i => canonicalMul (a i,b i)) := by
     rw [vectorProducts,vectorPairs_ofFn,List.map_ofFn]
     rfl
   have hd : ∀ q∈vectorProducts (List.ofFn a,List.ofFn b),0< value q.2.2 := by
     rw [he]
     intro q hq
     obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
     exact canonicalMul_denpos _ _ (ha i) (hb i)
   have hh := signed_fold_sum (vectorProducts (List.ofFn a,List.ofFn b)) signedZero hd zero_denpos
   refine ⟨hh.1,?_⟩
   rw [signedDot,signedSum,hh.2,zero_value,zero_add,he,List.map_ofFn,List.sum_ofFn]
   apply Finset.sum_congr rfl
   intro i hi
   exact canonicalMul_value (a i) (b i) (ha i) (hb i)

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.SignedVectorArithmetic
noncomputable section

open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem canonicalSub_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     0< value (canonicalSub (a,b)).2.2 := canonicalAdd_denpos a _ ha hb
 theorem canonicalSub_value (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     signedFractionValue (canonicalSub (a,b))=signedFractionValue a-signedFractionValue b := by
   change signedFractionValue (canonicalAdd (a,signedFractionNeg b))=_
   rw [canonicalAdd_value a (signedFractionNeg b) ha hb,signedFractionNeg_value,sub_eq_add_neg]

theorem vectorSub_ofFn {n : ℕ} (a b : Fin n → SignedWords) :
     vectorSub (List.ofFn a,List.ofFn b)=List.ofFn (fun i => canonicalSub (a i,b i)) := by
   rw [vectorSub,vectorPairs_ofFn,List.map_ofFn]
   rfl
 
 theorem vectorScale_ofFn {n : ℕ} (a : Fin n → SignedWords) (b : SignedWords) :
     vectorScale (List.ofFn a,b)=List.ofFn (fun i => canonicalMul (a i,b)) := by
   rw [vectorScale,List.map_ofFn]
   rfl

theorem signed_num_positive_of_nonzero (s : SignedWords) (h : signedFractionValue s≠0) : 0< value s.2.1 := by
   by_contra hn
   have hz : value s.2.1=0 := by omega
   apply h
   cases hb : s.1 <;> simp [signedFractionValue,signedValue,hb,hz]

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.RationalVectorSemantics
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

theorem represents_dot {n : ℕ} {A B : SignedVector} {v w : Vec n}
     (hA : RepresentsVector A v) (hB : RepresentsVector B w) :
     0< value (signedDot (A,B)).2.2 ∧
       (signedFractionValue (signedDot (A,B)):ℝ)=inner ℝ v w := by
   obtain ⟨a,rfl,ha,hv⟩ := hA
   obtain ⟨b,rfl,hb,hw⟩ := hB
   have hh := signedDot_ofFn a b ha hb
   refine ⟨hh.1,?_⟩
   rw [hh.2]
   simp only [Rat.cast_sum,Rat.cast_mul,hv,hw,PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
   apply Finset.sum_congr rfl
   intro i hi
   ring

 theorem represents_sub {n : ℕ} {A B : SignedVector} {v w : Vec n}
     (hA : RepresentsVector A v) (hB : RepresentsVector B w) :
     RepresentsVector (vectorSub (A,B)) (v-w) := by
   obtain ⟨a,rfl,ha,hv⟩ := hA
   obtain ⟨b,rfl,hb,hw⟩ := hB
   refine ⟨fun i => canonicalSub (a i,b i),vectorSub_ofFn a b,?_,?_⟩
   · intro i
     exact canonicalSub_denpos _ _ (ha i) (hb i)
   · intro i
     rw [canonicalSub_value _ _ (ha i) (hb i),Rat.cast_sub,hv,hw]
     rfl

 theorem represents_scale {n : ℕ} {A : SignedVector} {v : Vec n}
     (hA : RepresentsVector A v) (s : SignedWords) (hs : 0< value s.2.2) :
     RepresentsVector (vectorScale (A,s)) ((signedFractionValue s:ℝ) • v) := by
   obtain ⟨a,rfl,ha,hv⟩ := hA
   refine ⟨fun i => canonicalMul (a i,s),vectorScale_ofFn a s,?_,?_⟩
   · intro i
     exact canonicalMul_denpos _ _ (ha i) hs
   · intro i
     rw [canonicalMul_value _ _ (ha i) hs,Rat.cast_mul,hv]
     simp only [PiLp.smul_apply,smul_eq_mul]
     ring

 theorem represents_projection {n : ℕ} {A B : SignedVector} {v w : Vec n}
     (hA : RepresentsVector A v) (hB : RepresentsVector B w) (hw0 : w≠0) :
     RepresentsVector (gsProjection (A,B)) ((inner ℝ v w/inner ℝ w w) • w) := by
   have hdot := represents_dot hA hB
   have hnorm := represents_dot hB hB
   have hnorm0 : inner ℝ w w≠0 := by rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hw0)
   have hn : 0< value (signedDot (B,B)).2.1 :=
     signed_num_positive_of_nonzero _ (by intro hz; rw [hz,Rat.cast_zero] at hnorm; exact hnorm0 hnorm.2.symm)
   have hden := canonicalDiv_denpos (signedDot (A,B)) (signedDot (B,B)) hdot.1 hn
   have hval : (signedFractionValue (gsCoefficient (A,B)):ℝ)=inner ℝ v w/inner ℝ w w := by
     change (signedFractionValue (canonicalDiv (signedDot (A,B),signedDot (B,B))):ℝ)=_
     rw [canonicalDiv_value _ _ hdot.1 hn,Rat.cast_div,hdot.2,hnorm.2]
   have h := represents_scale hB (gsCoefficient (A,B)) hden
   simpa only [gsProjection,hval] using h

 theorem represents_subtract_fold {n : ℕ} (xs : List SignedVector) (vs : List (Vec n))
     (hxs : List.Forall₂ RepresentsVector xs vs) (A : SignedVector) (v : Vec n)
     (hA : RepresentsVector A v) :
     RepresentsVector (xs.foldl (fun b a => subtractVector (a,b)) A) (v-vs.sum) := by
   induction hxs generalizing A v with
   | nil => simpa using hA
   | @cons a b xs vs hab htail ih =>
     rw [List.foldl_cons]
     have h := ih (vectorSub (A,a)) (v-b) (represents_sub hA hab)
     have he : v-b-vs.sum=v-(b::vs).sum := by simp only [List.sum_cons]; abel
     simpa only [subtractVector,he] using h

 theorem represents_gsRow {n : ℕ} {A : SignedVector} {v : Vec n}
     (hA : RepresentsVector A v) (xs : List SignedVector) (vs : List (Vec n))
     (hxs : List.Forall₂ RepresentsVector xs vs) (hn : ∀ w∈vs,w≠0) :
     RepresentsVector (gsRow (A,xs))
       (v-(vs.map (fun w => (inner ℝ v w/inner ℝ w w) • w)).sum) := by
   have hp : List.Forall₂ RepresentsVector (gsProjections (A,xs))
       (vs.map (fun w => (inner ℝ v w/inner ℝ w w) • w)) := by
     unfold gsProjections
     induction hxs with
     | nil => exact .nil
     | @cons a b xs vs hab htail ih =>
       simp only [List.map_cons]
       exact .cons (represents_projection hA hab (hn b (by simp)))
         (ih (fun w hw => hn w (by simp [hw])))
   exact represents_subtract_fold _ _ hp A v hA

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.BinaryRootStep
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.ListReplacementCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds
variable {α : Type} [Coding α]

theorem replaceList_ofFn {n : ℕ} (default : α) (f : Fin n → α) (i : Fin n) (a : α) :
     replaceList default (List.ofFn f,(i.val,a))=List.ofFn (Function.update f i a) := by
   apply List.ext_getElem
   · simp [replaceList]
   · intro j hj hk
     have hjn : j< n := by simpa using hk
     simp only [replaceList,List.getElem_map,List.getElem_range,replaceChoice]
     rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem (by simpa using hjn)]
     simp only [Option.getD_some,List.getElem_ofFn,Function.update_apply]
     simp only [Fin.ext_iff,Fin.val_mk]
end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLLovaszScalar
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 
 theorem threeQuarter_den : 0< value threeQuarter.2.2 := by decide
 theorem threeQuarter_value : signedFractionValue threeQuarter=(3/4:ℚ) := by
   norm_num [threeQuarter,signedFractionValue,signedValue,value]
 
 
 theorem fractionMagnitude (s : SignedWords) : fractionValue s.2=|signedFractionValue s| := by
   rcases s with ⟨b,N,D⟩
   cases b <;> simp [fractionValue,signedFractionValue,signedValue,abs_div,
     abs_of_nonneg (show (0:ℚ)≤ value N by positivity),abs_of_nonneg (show (0:ℚ)≤ value D by positivity)]

 theorem lovaszBad_correct (s : LovaszScalarInput)
     (hm : 0< value s.1.2.2) (hp : 0< value s.2.1.2.2) (hn : 0< value s.2.2.2.2)
     (hp0 : 0≤ signedFractionValue s.2.1) (hn0 : 0≤ signedFractionValue s.2.2) :
     lovaszBad s=true ↔ signedFractionValue s.2.2+(signedFractionValue s.1)^2*signedFractionValue s.2.1<
       (3/4:ℚ)*signedFractionValue s.2.1 := by
   have hD1 := canonicalMul_denpos s.1 s.1 hm hm
   have hD2 := canonicalMul_denpos (canonicalMul (s.1,s.1)) s.2.1 hD1 hp
   have hDL := canonicalAdd_denpos s.2.2 (canonicalMul (canonicalMul (s.1,s.1),s.2.1)) hn hD2
   have hDR := canonicalMul_denpos threeQuarter s.2.1 threeQuarter_den hp
   have hL : signedFractionValue (lovaszLeft s)=signedFractionValue s.2.2+
       (signedFractionValue s.1)^2*signedFractionValue s.2.1 := by
     rw [lovaszLeft,canonicalAdd_value _ _ hn hD2,canonicalMul_value _ _ hD1 hp,canonicalMul_value _ _ hm hm,pow_two]
   have hR : signedFractionValue (lovaszRight s)=(3/4:ℚ)*signedFractionValue s.2.1 := by
     rw [lovaszRight,canonicalMul_value _ _ threeQuarter_den hp,threeQuarter_value]
   have hL0 : 0≤ signedFractionValue (lovaszLeft s) := by rw [hL]; positivity
   have hR0 : 0≤ signedFractionValue (lovaszRight s) := by rw [hR]; positivity
   have htest := fractionLE_correct (lovaszRight s).2 (lovaszLeft s).2 hDR hDL
   rw [fractionMagnitude,fractionMagnitude,abs_of_nonneg hR0,abs_of_nonneg hL0] at htest
   have hb : lovaszBad s=true ↔ ¬fractionLE ((lovaszRight s).2,(lovaszLeft s).2)=true := by
     cases hh : fractionLE ((lovaszRight s).2,(lovaszLeft s).2) <;> simp [lovaszBad,lovaszTest,lovaszMagnitudes,Function.comp_apply,hh]
   rw [hb,htest,not_le,hL,hR]

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.SignedNearest
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem nearest_nat_error (a d : ℕ) (hd : 0< d) :
     |(a:ℚ)/d-((2*a+d)/(2*d):ℕ)|≤(1/2:ℚ) := by
   let r := (2*a+d)/(2*d)
   have hd2 : 0<2*d := by omega
   have hlo := Nat.div_mul_le_self (2*a+d) (2*d)
   have hhi := Nat.lt_mul_div_succ (2*a+d) hd2
   have hloQ : (r:ℚ)*(2*d)≤2*a+d := by exact_mod_cast hlo
   have hhiQ : (2*a+d:ℚ)<(2*d)*(r+1) := by exact_mod_cast hhi
   have hdQ : (0:ℚ)< d := by exact_mod_cast hd
   apply abs_le.mpr
   constructor
   · rw [le_sub_iff_add_le]
     apply (le_div_iff₀ hdQ).mpr
     nlinarith
   · rw [sub_le_iff_le_add]
     apply (div_le_iff₀ hdQ).mpr
     nlinarith

 theorem nearestMagnitude_value (s : FractionWords) (hd : 0< value s.2) :
     value (nearestMagnitude s)=(2*value s.1+value s.2)/(2*value s.2) := by
   have hd' : 0< value (false::s.2) := by simp [value]; omega
   rw [nearestMagnitude,(divide_value _ _ hd').1,nearestNumerator,sumWords_value]
   simp [value,Nat.mul_comm]

 theorem signedNearest_error (s : SignedWords) (hd : 0< value s.2.2) :
     |signedFractionValue s-(signedValue (signedNearest s).1 (signedNearest s).2:ℚ)|≤(1/2:ℚ) := by
   rcases s with ⟨b,N,D⟩
   have h := nearest_nat_error (value N) (value D) hd
   cases b <;> simp only [signedFractionValue,signedNearest,signedValue,
     Bool.false_eq_true,if_false,if_true,Int.cast_natCast,Int.cast_neg,nearestMagnitude_value (N,D) hd]
   · exact h
   · have he : -(value N:ℚ)/value D+(((2*value N+value D)/(2*value D):ℕ):ℚ)=
         -((value N:ℚ)/value D-(((2*value N+value D)/(2*value D):ℕ):ℚ)) := by ring
     simpa only [sub_neg_eq_add,he,abs_neg] using h

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLSizeReductionMath
noncomputable section

namespace EdgeSublinearMWIS.Main.LLLBounds.GS
open LLLFactor.RedBasis LLLFactor.Reduction
section GS
variable {n : ℕ}

lemma gs_orth (b : Fin n → Vec n) {i j : Fin n} (h : i ≠ j) :
    inner ℝ (gs b i) (gs b j) = 0 :=
  InnerProductSpace.gramSchmidt_orthogonal ℝ b h

lemma mu_eq (b : Fin n → Vec n) (i j : Fin n) :
    mu b i j = inner ℝ (gs b j) (b i) / inner ℝ (gs b j) (gs b j) := by
  unfold mu; rw [real_inner_comm]

lemma b_eq (b : Fin n → Vec n) (i : Fin n) :
    b i = gs b i + ∑ j ∈ Finset.Iio i, mu b i j • gs b j := by
  have h := InnerProductSpace.gramSchmidt_def'' ℝ b i
  conv_lhs => rw [h]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mu_eq]
  simp only [gs, real_inner_self_eq_norm_sq]
  simp

lemma proj_id (b : Fin n → Vec n) (i : Fin n) (δ : Vec n)
    (hδ : δ ∈ Submodule.span ℝ (gs b '' Set.Iio i)) :
    ∑ j ∈ Finset.Iio i, (inner ℝ (gs b j) δ / inner ℝ (gs b j) (gs b j)) • gs b j = δ := by
  induction hδ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    have hl' : l ∈ Finset.Iio i := by simpa using hl
    rw [Finset.sum_eq_single_of_mem l hl']
    · by_cases h0 : gs b l = 0
      · simp [h0]
      · have : inner ℝ (gs b l) (gs b l) ≠ 0 := by simpa using h0
        rw [div_self this, one_smul]
    · intro j _ hj
      rw [gs_orth b hj, zero_div, zero_smul]
  | zero => simp
  | add x y _ _ ihx ihy =>
    simp only [inner_add_right, add_div, add_smul, Finset.sum_add_distrib, ihx, ihy]
  | smul a x _ ihx =>
    simp only [inner_smul_right, mul_div_assoc, mul_smul, ← Finset.smul_sum, ihx]

lemma gs_shift (b b' : Fin n → Vec n) (t : Fin n)
    (h : ∀ i ≤ t, b' i - b i ∈ Submodule.span ℝ (gs b '' Set.Iio i)) :
    ∀ i ≤ t, gs b' i = gs b i := by
  intro i
  induction i using WellFoundedLT.induction with
  | _ i ih =>
  intro hi
  have key : ∀ j ∈ Finset.Iio i, gs b' j = gs b j := fun j hj =>
    ih j (Finset.mem_Iio.1 hj) ((Finset.mem_Iio.1 hj).le.trans hi)
  have h1 := b_eq b i
  have h2 := b_eq b' i
  have hp := proj_id b i (b' i - b i) (h i hi)
  have hb' : b' i = b i + (b' i - b i) := by abel
  have e1 : b i - gs b i = ∑ j ∈ Finset.Iio i, mu b i j • gs b j := by
    rw [sub_eq_iff_eq_add']; exact h1
  have hsum : ∑ j ∈ Finset.Iio i, mu b' i j • gs b' j =
      (b i - gs b i) + (b' i - b i) := by
    rw [← hp, e1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mu_eq, mu_eq, key j hj, ← add_smul, ← add_div, ← inner_add_right, add_sub_cancel]
  have : gs b' i = gs b i := by
    have := h2
    rw [hsum] at this
    have h3 : gs b' i = b' i - ((b i - gs b i) + (b' i - b i)) := by
      rw [eq_sub_iff_add_eq]; exact this.symm
    rw [h3]; abel
  exact this

lemma reduceBy_self (c : Fin n → Vec n) (κ l : Fin n) (r : ℤ) :
    reduceBy c κ l r κ = c κ - (r : ℝ) • c l := by
  simp [reduceBy]

lemma reduceBy_ne (c : Fin n → Vec n) (κ l : Fin n) (r : ℤ) (j : Fin n) (h : j ≠ κ) :
    reduceBy c κ l r j = c j := by
  simp [reduceBy, Function.update_of_ne h]

lemma gs_reduceBy (c : Fin n → Vec n) (κ l : Fin n) (hl : l < κ) (r : ℤ) (i : Fin n) :
    gs (reduceBy c κ l r) i = gs c i := by
  refine gs_shift c (reduceBy c κ l r) i ?_ i le_rfl
  intro i' _
  by_cases h : i' = κ
  · subst h
    rw [reduceBy_self]
    have h1 : c l ∈ Submodule.span ℝ (gs c '' Set.Iic l) :=
      InnerProductSpace.mem_span_gramSchmidt ℝ c (le_refl l)
    have h2 : c l ∈ Submodule.span ℝ (gs c '' Set.Iio i') :=
      Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iio.2 hl)) h1
    have : c i' - (r : ℝ) • c l - c i' = -((r : ℝ) • c l) := by abel
    rw [this]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ h2)
  · rw [reduceBy_ne c κ l r i' h, sub_self]; exact Submodule.zero_mem _

lemma mu_reduceBy (c : Fin n → Vec n) (κ l : Fin n) (hl : l < κ) (r : ℤ) (i j : Fin n) :
    mu (reduceBy c κ l r) i j = if i = κ then mu c κ j - r * mu c l j else mu c i j := by
  rw [mu_eq, gs_reduceBy c κ l hl]
  by_cases h : i = κ
  · subst h
    rw [if_pos rfl, reduceBy_self, mu_eq, mu_eq, inner_sub_right, real_inner_smul_right, sub_div,
      mul_div_assoc]
  · rw [if_neg h, reduceBy_ne c κ l r i h, mu_eq]

lemma mu_self (c : Fin n → Vec n) (l : Fin n) (h : gs c l ≠ 0) : mu c l l = 1 := by
  rw [mu_eq]
  have h1 := b_eq c l
  have h2 : inner ℝ (gs c l) (c l) = inner ℝ (gs c l) (gs c l) := by
    conv_lhs => rw [h1]
    rw [inner_add_right, inner_sum]
    have : ∑ x ∈ Finset.Iio l, inner ℝ (gs c l) (mu c l x • gs c x) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [real_inner_smul_right, gs_orth c (Finset.mem_Iio.1 hx).ne', mul_zero]
    rw [this, add_zero]
  rw [h2]
  exact div_self (by simpa using h)

lemma mu_zero_of_lt (c : Fin n → Vec n) {i j : Fin n} (h : i < j) : mu c i j = 0 := by
  have := InnerProductSpace.gramSchmidt_inv_triangular ℝ c h
  rw [mu_eq]; change inner ℝ (InnerProductSpace.gramSchmidt ℝ c j) (c i) = 0 at this
  rw [show inner ℝ (gs c j) (c i) = 0 from this, zero_div]

end GS
end EdgeSublinearMWIS.Main.LLLBounds.GS
end


-- Solutions.GramSchmidtFoldSemantics
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

theorem finitePrefix_succ {α : Type} {n k : ℕ} (f : Fin n → α) (hk : k+1≤ n) :
     finitePrefix f (k+1) hk=finitePrefix f k (by omega)++[f ⟨k,by omega⟩] := by
   unfold finitePrefix
   rw [List.ofFn_succ']
   simp only [List.concat_eq_append,Fin.val_castSucc,Fin.val_last]

 theorem prefix_sum {α : Type} [AddCommMonoid α] {n : ℕ}
     (f : Fin n → α) (i : Fin n) :
     (finitePrefix f i.val (by omega)).sum=∑ j∈Finset.Iio i,f j := by
   rw [finitePrefix,List.sum_ofFn]
   apply Finset.sum_bij (fun j hj => (⟨j.val,lt_trans j.isLt i.isLt⟩:Fin n))
   · intro j hj
     simp only [Finset.mem_Iio,Fin.lt_def]
     exact j.isLt
   · intro a ha b hb he
     exact Fin.ext (congrArg (fun x : Fin n => x.val) he)
   · intro j hj
     refine ⟨⟨j.val,(show j < i from Finset.mem_Iio.mp hj)⟩,Finset.mem_univ _,?_⟩
     rfl
   · intro j hj
     rfl

 theorem represents_gsRow_exact {n : ℕ} (b : Fin n → Vec n) (hb : LinearIndependent ℝ b)
     (i : Fin n) (A : SignedVector) (xs : List SignedVector)
     (hA : RepresentsVector A (b i))
     (hxs : List.Forall₂ RepresentsVector xs (finitePrefix (gs b) i.val (by omega))) :
     RepresentsVector (gsRow (A,xs)) (gs b i) := by
   have hn : ∀ w∈finitePrefix (gs b) i.val (by omega),w≠0 := by
     intro w hw
     obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
     exact InnerProductSpace.gramSchmidt_ne_zero _ hb
   have h := represents_gsRow hA xs _ hxs hn
   have he : (finitePrefix (gs b) i.val (by omega)).map
       (fun w => (inner ℝ (b i) w/inner ℝ w w) • w)=
       finitePrefix (fun j => mu b i j • gs b j) i.val (by omega) := by
     simp only [finitePrefix,List.map_ofFn]
     rfl
   rw [he,prefix_sum] at h
   have hgs := LLLBounds.GS.b_eq b i
   have heq : b i-(∑ j∈Finset.Iio i,mu b i j • gs b j)=gs b i := by rw [hgs]; abel
   rwa [heq] at h

 theorem gsMatrix_append (xs : List SignedVector) (a : SignedVector) :
     gsMatrix (xs++[a])=gsAppend (a,gsMatrix xs) := by
   simp only [gsMatrix,List.foldl_append,List.foldl_cons,List.foldl_nil]

 theorem gsMatrix_prefix_rep {n : ℕ} (b : Fin n → Vec n) (hb : LinearIndependent ℝ b)
     (A : Fin n → SignedVector) (hA : ∀ i,RepresentsVector (A i) (b i))
     (k : ℕ) (hk : k≤ n) :
     List.Forall₂ RepresentsVector (gsMatrix (finitePrefix A k hk))
       (finitePrefix (gs b) k hk) := by
   induction k with
   | zero => simp [finitePrefix,gsMatrix]
   | succ k ih =>
     rw [finitePrefix_succ,gsMatrix_append,gsAppend,finitePrefix_succ]
     apply List.rel_append (ih (by omega))
     apply List.Forall₂.cons _ List.Forall₂.nil
     exact represents_gsRow_exact b hb ⟨k,by omega⟩ _ _ (hA _) (ih (by omega))

 theorem gsMatrix_rep {n : ℕ} (b : Fin n → Vec n) (hb : LinearIndependent ℝ b)
     (A : Fin n → SignedVector) (hA : ∀ i,RepresentsVector (A i) (b i)) :
     List.Forall₂ RepresentsVector (gsMatrix (List.ofFn A)) (List.ofFn (gs b)) :=
   gsMatrix_prefix_rep b hb A hA n le_rfl

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.SignedCanonicalBounds
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem signedReduced_idempotent (s : SignedWords) (hd : 0< value s.2.2) :
     SignedCanonical (signedReduced s) := by
   change signedReduced (signedReduced s)=signedReduced s
   rw [signedReduced_canonical _ (signedReduced_denpos s hd),signedReduced_value s hd,
     signedReduced_canonical s hd]

 theorem canonicalSub_canonical (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     SignedCanonical (canonicalSub (a,b)) :=
   signedReduced_idempotent _ (signedFractionAdd_denpos a (signedFractionNeg b) ha hb)

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.GramSchmidtCanonical
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

 theorem vectorSub_canonical {n : ℕ} {A B : SignedVector} {v w : Vec n}
     (hA : RepresentsVector A v) (hB : RepresentsVector B w) : VectorCanonical (vectorSub (A,B)) := by
   obtain ⟨a,rfl,ha,hv⟩ := hA
   obtain ⟨b,rfl,hb,hw⟩ := hB
   rw [vectorSub_ofFn]
   intro s hs
   obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
   exact canonicalSub_canonical _ _ (ha i) (hb i)

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.IntegralLLLPotential
noncomputable section

open scoped BigOperators Classical
open Matrix LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.LLLBounds

theorem inner_embed {n : ℕ} (b : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    inner ℝ (embed b i) (embed b j) = ((∑ k, b i k*b j k : ℤ) : ℝ) := by
  simp [embed,PiLp.inner_apply,real_inner_comm,mul_comm]

theorem integral_gram {n : ℕ} (b : Matrix (Fin n) (Fin n) ℤ) (i : ℕ) (hi : i≤ n) :
    ∃ z : ℤ, gram (embed b) i=(z:ℝ) := by
  let A : Matrix (Fin i) (Fin i) ℤ := fun j k =>
    ∑ l, b (Fin.castLE hi j) l*b (Fin.castLE hi k) l
  refine ⟨A.det,?_⟩
  rw [LLLFactor.Reduction.gram,dif_pos hi,Int.cast_det]
  congr 1
  ext j k
  exact inner_embed b _ _

theorem gram_ge_one {n : ℕ} (b : Matrix (Fin n) (Fin n) ℤ)
    (hb : LinearIndependent ℝ (embed b)) (i : ℕ) (hi : i≤ n) :
    1≤ gram (embed b) i := by
  have hpos := (gram_eq_prod_gs (embed b) hb).1 i hi |>.2
  obtain ⟨z,hz⟩ := integral_gram b i hi
  rw [hz] at hpos ⊢
  have hz0 : 0< z := by exact_mod_cast hpos
  have hz1 : 1≤ z := by omega
  exact_mod_cast hz1

theorem reduce_embed {n : ℕ} (b : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) (r : ℤ) :
    reduceBy (embed b) i j r = embed (Function.update b i (fun k => b i k-r*b j k)) := by
  unfold Matrix at b
  funext a
  by_cases ha : a=i
  · subst a
    ext k
    simp [reduceBy,embed,Function.update_self]
  · ext k
    simp [reduceBy,embed,ha,Function.update_of_ne]

end EdgeSublinearMWIS.Main.LLLBounds
end


-- Solutions.IntegralLLLClosure
noncomputable section

open scoped Classical
open Matrix LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.LLLBounds

theorem integral_reduce {n : ℕ} {b : Fin n → Vec n} (hb : IntegralRows b)
    (i j : Fin n) (r : ℤ) : IntegralRows (reduceBy b i j r) := by
  obtain ⟨B,rfl⟩ := hb
  exact ⟨_,reduce_embed B i j r⟩

end EdgeSublinearMWIS.Main.LLLBounds
end


-- Solutions.IntegralLLLInitialBound
noncomputable section

open scoped BigOperators Classical
open Matrix LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.LLLBounds

 theorem factorial_le_two_square (i : ℕ) : i.factorial≤2^(i*i) := by
   calc
     i.factorial≤ i^i := Nat.factorial_le_pow i
     _≤(2^i)^i := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) i
     _=2^(i*i) := (pow_mul 2 i i).symm

 theorem integer_inner_bound {n L : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
     (hB : ∀ i j, |B i j|≤(2:ℤ)^L) (i j : Fin n) :
     |∑ k, B i k*B j k|≤(2:ℤ)^(n+2*L) := by
   calc
     _ ≤ ∑ k : Fin n, |B i k*B j k| := Finset.abs_sum_le_sum_abs _ _
     _ ≤ ∑ _k : Fin n, (2:ℤ)^(2*L) := by
       apply Finset.sum_le_sum
       intro k hk
       rw [abs_mul,show 2*L=L+L by omega,pow_add]
       exact mul_le_mul (hB i k) (hB j k) (abs_nonneg _) (by positivity)
     _ = (n:ℤ)*(2:ℤ)^(2*L) := by simp
     _ ≤ (2:ℤ)^n*(2:ℤ)^(2*L) := by
       apply mul_le_mul_of_nonneg_right _ (by positivity)
       exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self : n<2^n)
     _ = _ := (pow_add _ _ _).symm

 theorem gram_initial_upper {n L : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
     (hB : ∀ i j, |B i j|≤(2:ℤ)^L) (i : ℕ) (hi : i≤ n) :
     LLLFactor.Reduction.gram (embed B) i≤(2:ℝ)^(n*n+(n+2*L)*n) := by
   let A : Matrix (Fin i) (Fin i) ℤ := fun j k =>
     ∑ l, B (Fin.castLE hi j) l*B (Fin.castLE hi k) l
   have hg : LLLFactor.Reduction.gram (embed B) i=(A.det:ℝ) := by
     rw [LLLFactor.Reduction.gram,dif_pos hi,Int.cast_det]
     congr 1
     ext j k
     exact inner_embed B _ _
   have hA : ∀ j k, |A j k|≤(2:ℤ)^(n+2*L) := fun j k => integer_inner_bound B hB _ _
   have hd : |A.det|≤(i.factorial:ℤ)*((2:ℤ)^(n+2*L))^i := by
     simpa using (Matrix.det_le (abv:=AbsoluteValue.abs) hA)
   have hf : (i.factorial:ℤ)≤(2:ℤ)^(i*i) := by exact_mod_cast factorial_le_two_square i
   have hbound : A.det≤(2:ℤ)^(n*n+(n+2*L)*n) := by
     calc
       _≤|A.det| := le_abs_self _
       _≤(i.factorial:ℤ)*((2:ℤ)^(n+2*L))^i := hd
       _≤(2:ℤ)^(i*i)*((2:ℤ)^(n+2*L))^i :=
         mul_le_mul_of_nonneg_right hf (by positivity)
       _=(2:ℤ)^(i*i+(n+2*L)*i) := by rw [← pow_mul,← pow_add]
       _≤(2:ℤ)^(n*n+(n+2*L)*n) := by
         apply pow_le_pow_right₀ (by norm_num)
         nlinarith
   rw [hg]
   exact_mod_cast hbound

 theorem potential_initial_upper {n L : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
     (hb : LinearIndependent ℝ (embed B)) (hB : ∀ i j, |B i j|≤(2:ℤ)^L) :
     potD (embed B)≤(2:ℝ)^(n*(n*n+(n+2*L)*n)) := by
   let H := n*n+(n+2*L)*n
   have hcard : (Finset.Ioo 0 n).card≤ n := by simp [Nat.card_Ioo]
   calc
     _≤∏ _i∈Finset.Ioo 0 n, (2:ℝ)^H := by
       apply Finset.prod_le_prod
       · intro i hi
         exact ((gram_eq_prod_gs (embed B) hb).1 i (by have h:=Finset.mem_Ioo.mp hi; omega)).2.le
       · intro i hi
         exact gram_initial_upper B hB i (by have h:=Finset.mem_Ioo.mp hi; omega)
     _=((2:ℝ)^H)^((Finset.Ioo 0 n).card) := by simp
     _=(2:ℝ)^(H*((Finset.Ioo 0 n).card)) := (pow_mul _ _ _).symm
     _≤(2:ℝ)^(n*H) := by
       apply pow_le_pow_right₀ (by norm_num)
       nlinarith

end EdgeSublinearMWIS.Main.LLLBounds

namespace EdgeSublinearMWIS.Main.LLLBounds
 
end EdgeSublinearMWIS.Main.LLLBounds
end


-- Solutions.LLLSizeStepCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem nearestIntegerCode_denpos (s : SignedWords) : 0< value (nearestIntegerCode s).2.2 := by change 0< value [true]; decide
 theorem nearestIntegerCode_value (s : SignedWords) :
     signedFractionValue (nearestIntegerCode s)=(signedValue (signedNearest s).1 (signedNearest s).2:ℚ) := by
   simp [signedFractionValue,nearestIntegerCode,value]

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLSizeStepSemantics
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

 theorem lookup_ofFn_default {α : Type} {n : ℕ} (A : Fin n → α) (i : Fin n) (a : α) :
     ((List.ofFn A).drop i.val).headD a=A i := by
   rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem (by simpa using i.isLt)]
   simp

 theorem coefficient_represents {n : ℕ} {A B : SignedVector} {v w : Vec n}
     (hA : RepresentsVector A v) (hB : RepresentsVector B w) (hw : w≠0) :
     0< value (gsCoefficient (A,B)).2.2 ∧
       (signedFractionValue (gsCoefficient (A,B)):ℝ)=inner ℝ v w/inner ℝ w w := by
   have hdot := represents_dot hA hB
   have hnorm := represents_dot hB hB
   have hnorm0 : inner ℝ w w≠0 := by
     rw [real_inner_self_eq_norm_sq]
     exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
   have hn : 0< value (signedDot (B,B)).2.1 :=
     signed_num_positive_of_nonzero _ (by intro hz; rw [hz,Rat.cast_zero] at hnorm; exact hnorm0 hnorm.2.symm)
   refine ⟨canonicalDiv_denpos _ _ hdot.1 hn,?_⟩
   change (signedFractionValue (canonicalDiv (signedDot (A,B),signedDot (B,B))):ℝ)=_
   rw [canonicalDiv_value _ _ hdot.1 hn,Rat.cast_div,hdot.2,hnorm.2]

 theorem sizeStep_correct {n : ℕ} (b : Fin n → Vec n) (hb : LinearIndependent ℝ b)
     (A C : Fin n → SignedVector) (hA : ∀ i,RepresentsVector (A i) (b i))
     (hC : ∀ i,RepresentsVector (C i) (gs b i)) (hcan : ∀ i,VectorCanonical (A i))
     (i j : Fin n) :
     ∃ (r : ℤ) (A' : Fin n → SignedVector), IsNearestInt r (mu b i j) ∧
       sizeStep ((i.val,j.val),(List.ofFn A,List.ofFn C))=(List.ofFn A',List.ofFn C) ∧
       (∀ k,RepresentsVector (A' k) (reduceBy b i j r k)) ∧
       (∀ k,VectorCanonical (A' k)) := by
   let s : SizeStepInput := ((i.val,j.val),(List.ofFn A,List.ofFn C))
   have hcoef : sizeCoefficient s=gsCoefficient (A i,C j) := by
     dsimp only [sizeCoefficient,s]
     rw [lookup_ofFn_default,lookup_ofFn_default]
   have hc := coefficient_represents (hA i) (hC j) (InnerProductSpace.gramSchmidt_ne_zero j hb)
   have hcvalue : (signedFractionValue (sizeCoefficient s):ℝ)=mu b i j := by
     rw [hcoef,hc.2]
     rfl
   have hcden : 0< value (sizeCoefficient s).2.2 := by rw [hcoef]; exact hc.1
   let r := signedValue (signedNearest (sizeCoefficient s)).1 (signedNearest (sizeCoefficient s)).2
   have hnear : IsNearestInt r (mu b i j) := by
     have hq := signedNearest_error (sizeCoefficient s) hcden
     have hq' : |signedFractionValue (sizeCoefficient s)-(r:ℚ)|≤(1/2:ℚ) := hq
     have hr : |(signedFractionValue (sizeCoefficient s):ℝ)-(r:ℝ)|≤(1/2:ℝ) := by
       have hh : ((|signedFractionValue (sizeCoefficient s)-(r:ℚ)|:ℚ):ℝ)≤((1/2:ℚ):ℝ) := by exact_mod_cast hq'
       simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_intCast,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hh
     rwa [hcvalue] at hr
   have hrvalue : (signedFractionValue (sizeInteger s):ℝ)=(r:ℝ) := by
     change (signedFractionValue (nearestIntegerCode (sizeCoefficient s)):ℝ)=_
     rw [nearestIntegerCode_value,Rat.cast_intCast]
   have hrden : 0< value (sizeInteger s).2.2 := nearestIntegerCode_denpos _
   have hscl := represents_scale (hA j) (sizeInteger s) hrden
   rw [hrvalue] at hscl
   have hrow : sizeNewRow s=vectorSub (A i,vectorScale (A j,sizeInteger s)) := by
     dsimp only [sizeNewRow,s]
     rw [lookup_ofFn_default,lookup_ofFn_default]
   have hnew : RepresentsVector (sizeNewRow s) (b i-(r:ℝ) • b j) := by
     rw [hrow]
     exact represents_sub (hA i) hscl
   have hnewcan : VectorCanonical (sizeNewRow s) := by
     rw [hrow]
     exact vectorSub_canonical (hA i) hscl
   let A' := Function.update A i (sizeNewRow s)
   refine ⟨r,A',hnear,?_,?_,?_⟩
   · change (replaceList [] (List.ofFn A,(i.val,sizeNewRow s)),List.ofFn C)=_
     rw [replaceList_ofFn]
   · intro k
     by_cases hk : k=i
     · subst k
       simpa only [A',reduceBy,Function.update_self] using hnew
     · simpa only [A',reduceBy,Function.update_of_ne hk] using hA k
   · intro k
     by_cases hk : k=i
     · subst k
       simpa only [A',Function.update_self] using hnewcan
     · simpa only [A',Function.update_of_ne hk] using hcan k

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLReductionBasis
noncomputable section

set_option backward.isDefEq.respectTransparency false
open LLLFactor.Reduction LLLFactor.RedBasis
namespace EdgeSublinearMWIS.Main.LLLBounds
theorem reduce_li {n : ℕ} (b : Fin n → Vec n) (hb : LinearIndependent ℝ b)
    (κ l : Fin n) (hne : κ ≠ l) (r : ℤ) : LinearIndependent ℝ (reduceBy b κ l r) := by
  apply hb.update κ (b κ - (r : ℝ) • b l)
  refine ⟨1, by simp, Finsupp.single κ 1 - Finsupp.single l (r : ℝ), ?_, ?_⟩
  · simp [hne]
  · simp

theorem reduce_le {n : ℕ} (b : Fin n → Vec n) (κ l : Fin n) (r : ℤ) :
    latticeOf (reduceBy b κ l r) ≤ latticeOf b := by
  apply Submodule.span_le.mpr
  rintro v ⟨i, rfl⟩
  by_cases hi : i = κ
  · subst i
    simp only [reduceBy, Function.update_self]
    apply Submodule.sub_mem
    · exact Submodule.subset_span ⟨κ, rfl⟩
    · have h := (latticeOf b).smul_mem r (Submodule.subset_span (Set.mem_range_self l))
      simpa only [Int.cast_smul_eq_zsmul] using h
  · simpa [reduceBy, latticeOf, Function.update_of_ne hi] using
      (Submodule.subset_span (Set.mem_range_self i) : b i ∈ latticeOf b)

theorem reduce_lat {n : ℕ} (b : Fin n → Vec n) (κ l : Fin n) (hne : κ ≠ l) (r : ℤ) :
    latticeOf (reduceBy b κ l r) = latticeOf b := by
  apply le_antisymm (reduce_le b κ l r)
  have hinv : reduceBy (reduceBy b κ l r) κ l (-r) = b := by
    funext i
    by_cases hi : i = κ
    · subst i
      simp [reduceBy, Function.update_of_ne hne.symm]
    · simp [reduceBy, Function.update_of_ne hi]
  have h := reduce_le (reduceBy b κ l r) κ l (-r)
  rwa [hinv] at h


end EdgeSublinearMWIS.Main.LLLBounds
end


-- Solutions.LLLRowReduction
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.LLLBounds

theorem row_basis {n : ℕ} {i : Fin n} {m : ℕ} {b c : Fin n → Vec n}
     (h : RowReduction i m b c) (hb : LinearIndependent ℝ b) :
     LinearIndependent ℝ c ∧ latticeOf c=latticeOf b := by
   induction h with
   | zero b => exact ⟨hb,rfl⟩
   | succ m hm b c r near next ih =>
     have hne : i≠(⟨m,by omega⟩:Fin n) := by intro h; have:=congrArg Fin.val h; simp at this; omega
     have hc := ih (reduce_li b hb _ _ hne r)
     exact ⟨hc.1,hc.2.trans (reduce_lat b _ _ hne r)⟩

 theorem row_gs {n : ℕ} {i : Fin n} {m : ℕ} {b c : Fin n → Vec n}
     (h : RowReduction i m b c) : ∀ j, gs c j=gs b j := by
   induction h with
   | zero b => intro j; rfl
   | succ m hm b c r near next ih =>
     intro j
     exact (ih j).trans (GS.gs_reduceBy b i _ hm r j)

 theorem row_other {n : ℕ} {i : Fin n} {m : ℕ} {b c : Fin n → Vec n}
     (h : RowReduction i m b c) : ∀ j, j≠i → c j=b j := by
   induction h with
   | zero b => intro j hj; rfl
   | succ m hm b c r near next ih =>
     intro j hj
     exact (ih j hj).trans (GS.reduceBy_ne b i _ r j hj)

 theorem row_mu_other {n : ℕ} {i : Fin n} {m : ℕ} {b c : Fin n → Vec n}
     (h : RowReduction i m b c) (j k : Fin n) (hj : j≠i) : mu c j k=mu b j k := by
   simp only [mu,row_other h j hj,row_gs h k]

 theorem row_integral {n : ℕ} {i : Fin n} {m : ℕ} {b c : Fin n → Vec n}
     (h : RowReduction i m b c) (hb : IntegralRows b) : IntegralRows c := by
   induction h with
   | zero b => exact hb
   | succ m hm b c r near next ih => exact ih (integral_reduce hb _ _ r)

 theorem row_mu {n : ℕ} {i : Fin n} {m : ℕ} {b c : Fin n → Vec n}
     (h : RowReduction i m b c) (hb : LinearIndependent ℝ b) :
     (∀ j : Fin n, j.val< m → |mu c i j|≤(1/2:ℝ)) ∧
     (∀ j : Fin n, m≤ j.val → mu c i j=mu b i j) := by
   induction h with
   | zero b => exact ⟨fun j hj => by omega,fun j hj => rfl⟩
   | succ m hm b c r near next ih =>
     let l : Fin n := ⟨m,by omega⟩
     have hli : l< i := hm
     have hne : i≠l := hli.ne'
     have hbr : LinearIndependent ℝ (reduceBy b i l r) := reduce_li b hb i l hne r
     have hc := ih hbr
     have hself : mu b l l=1 := GS.mu_self b l (InnerProductSpace.gramSchmidt_ne_zero l hb)
     constructor
     · intro j hj
       by_cases hjm : j.val< m
       · exact hc.1 j hjm
       · have hjl : j=l := Fin.ext (by dsimp [l]; omega)
         subst j
         rw [hc.2 l (by dsimp [l]; omega),GS.mu_reduceBy b i l hli r i l,if_pos rfl,hself,mul_one]
         exact near
     · intro j hj
       rw [hc.2 j (by omega),GS.mu_reduceBy b i l hli r i j,if_pos rfl,
         GS.mu_zero_of_lt b (show l< j by change m< j.val; omega),mul_zero,sub_zero]

end EdgeSublinearMWIS.Main.LLLBounds
end


-- Solutions.LLLRowCode
noncomputable section

open scoped Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds LLLBounds

theorem rowCode_succ (m i : ℕ) (st : WordBasisState) :
     rowCode (m+1,(i,st))=rowCode (m,(i,sizeStep ((i,m),st))) := by
   simp [rowCode,rowPairs,List.range_succ,List.reverse_append]

 theorem rowCode_correct {n : ℕ} (b : Fin n → Vec n) (hb : LinearIndependent ℝ b)
     (A C : Fin n → SignedVector) (hA : ∀ i,RepresentsVector (A i) (b i))
     (hC : ∀ i,RepresentsVector (C i) (gs b i)) (hcan : ∀ i,VectorCanonical (A i))
     (i : Fin n) (m : ℕ) (hm : m≤ i.val) :
     ∃ (c : Fin n → Vec n) (A' : Fin n → SignedVector), RowReduction i m b c ∧
       rowCode (m,(i.val,(List.ofFn A,List.ofFn C)))=(List.ofFn A',List.ofFn C) ∧
       (∀ k,RepresentsVector (A' k) (c k)) ∧ (∀ k,VectorCanonical (A' k)) := by
   induction m generalizing b A with
   | zero => exact ⟨b,A,.zero b,rfl,hA,hcan⟩
   | succ m ih =>
     let j : Fin n := ⟨m,by omega⟩
     have hji : j< i := by change m< i.val; omega
     obtain ⟨r,A1,hnear,hstep,hA1,hcan1⟩ := sizeStep_correct b hb A C hA hC hcan i j
     have hb1 := reduce_li b hb i j hji.ne' r
     have hC1 : ∀ k,RepresentsVector (C k) (gs (reduceBy b i j r) k) := by
       intro k
       rw [GS.gs_reduceBy b i j hji r k]
       exact hC k
     obtain ⟨c,A',hrow,hexec,hA',hcan'⟩ := ih (reduceBy b i j r) hb1 A1 hA1 hC1 hcan1 (by omega)
     refine ⟨c,A',.succ m (by omega) b c r hnear hrow,?_,hA',hcan'⟩
     rw [rowCode_succ,hstep]
     exact hexec

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLSizePass
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.LLLBounds

theorem pass_basis {n : ℕ} {m : ℕ} {b c : Fin n → Vec n}
     (h : SizePass m b c) (hb : LinearIndependent ℝ b) :
     LinearIndependent ℝ c ∧ latticeOf c=latticeOf b := by
   induction h with
   | zero b => exact ⟨hb,rfl⟩
   | succ m hm b c d prior row ih =>
     have hc := ih hb
     have hd := row_basis row hc.1
     exact ⟨hd.1,hd.2.trans hc.2⟩

 theorem pass_gs {n : ℕ} {m : ℕ} {b c : Fin n → Vec n}
     (h : SizePass m b c) : ∀ j, gs c j=gs b j := by
   induction h with
   | zero b => intro j; rfl
   | succ m hm b c d prior row ih => intro j; exact (row_gs row j).trans (ih j)

 theorem pass_integral {n : ℕ} {m : ℕ} {b c : Fin n → Vec n}
     (h : SizePass m b c) (hb : IntegralRows b) : IntegralRows c := by
   induction h with
   | zero b => exact hb
   | succ m hm b c d prior row ih => exact row_integral row (ih hb)

 theorem pass_mu {n : ℕ} {m : ℕ} {b c : Fin n → Vec n}
     (h : SizePass m b c) (hb : LinearIndependent ℝ b) :
     ∀ i j : Fin n, i.val< m → j< i → |mu c i j|≤(1/2:ℝ) := by
   induction h with
   | zero b => intro i j hi hj; omega
   | succ m hm b c d prior row ih =>
     intro i j hi hj
     by_cases him : i.val< m
     · have hne : i≠(⟨m,hm⟩:Fin n) := by intro he; have:=congrArg Fin.val he; simp at this; omega
       rw [row_mu_other row i j hne]
       exact ih hb i j him hj
     · have he : i=(⟨m,hm⟩:Fin n) := Fin.ext (by change i.val=m; omega)
       subst i
       exact (row_mu row (pass_basis prior hb).1).1 j hj

theorem pass_gram {n : ℕ} {m : ℕ} {b c : Fin n → Vec n}
     (h : SizePass m b c) (hb : LinearIndependent ℝ b) (j : ℕ) (hj : j≤ n) :
     LLLFactor.Reduction.gram c j=LLLFactor.Reduction.gram b j := by
   rw [((gram_eq_prod_gs c (pass_basis h hb).1).1 j hj).1,
       ((gram_eq_prod_gs b hb).1 j hj).1]
   apply Finset.prod_congr rfl
   intro k hk
   rw [pass_gs h]

end EdgeSublinearMWIS.Main.LLLBounds
end


-- Solutions.LLLFullPassCode
noncomputable section

open scoped Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds LLLBounds

theorem fullSizeCode_succ (m : ℕ) (st : WordBasisState) :
     fullSizeCode (m+1,st)=rowCode (m,(m,fullSizeCode (m,st))) := by
   simp [fullSizeCode,List.range_succ,List.foldl_append,rowIteration]

 theorem fullSizeCode_correct {n : ℕ} (b : Fin n → Vec n) (hb : LinearIndependent ℝ b)
     (A C : Fin n → SignedVector) (hA : ∀ i,RepresentsVector (A i) (b i))
     (hC : ∀ i,RepresentsVector (C i) (gs b i)) (hcan : ∀ i,VectorCanonical (A i))
     (m : ℕ) (hm : m≤ n) :
     ∃ (c : Fin n → Vec n) (A' : Fin n → SignedVector), SizePass m b c ∧
       fullSizeCode (m,(List.ofFn A,List.ofFn C))=(List.ofFn A',List.ofFn C) ∧
       (∀ k,RepresentsVector (A' k) (c k)) ∧ (∀ k,VectorCanonical (A' k)) := by
   induction m with
   | zero => exact ⟨b,A,.zero b,rfl,hA,hcan⟩
   | succ m ih =>
     obtain ⟨c,A1,hpass,hprefix,hA1,hcan1⟩ := ih (by omega)
     have hc := (pass_basis hpass hb).1
     have hC1 : ∀ k,RepresentsVector (C k) (gs c k) := by
       intro k
       rw [pass_gs hpass k]
       exact hC k
     obtain ⟨d,A',hrow,hrowexec,hA',hcan'⟩ := rowCode_correct c hc A1 C hA1 hC1 hcan1 ⟨m,by omega⟩ m le_rfl
     refine ⟨d,A',.succ m (by omega) b c d hpass hrow,?_,hA',hcan'⟩
     rw [fullSizeCode_succ,hprefix]
     exact hrowexec

theorem forall2_ofFn_left {α β : Type} {R : α → β → Prop} {n : ℕ}
     (xs : List α) (f : Fin n → β) (h : List.Forall₂ R xs (List.ofFn f)) :
     ∃ A : Fin n → α, xs=List.ofFn A ∧ ∀ i,R (A i) (f i) := by
   have hlen : xs.length=n := by simpa using h.length_eq
   let A : Fin n → α := fun i => xs.get ⟨i.val,by rw [hlen]; exact i.isLt⟩
   refine ⟨A,?_,?_⟩
   · apply List.ext_getElem
     · simp [hlen]
     · intro i hi hj
       simp only [List.getElem_ofFn,A,List.get_eq_getElem]
   · intro i
     have hh := h.get (i:=i.val) (by rw [hlen]; exact i.isLt) (by simpa using i.isLt)
     simpa only [A,List.get_ofFn,Fin.cast_mk] using hh

 theorem sizePassCode_correct {n : ℕ} (b : Fin n → Vec n) (hb : LinearIndependent ℝ b)
     (A : Fin n → SignedVector) (hA : ∀ i,RepresentsVector (A i) (b i))
     (hcan : ∀ i,VectorCanonical (A i)) :
     ∃ (c : Fin n → Vec n) (A' C : Fin n → SignedVector), SizePass n b c ∧
       sizePassCode (List.ofFn A)=(List.ofFn A',List.ofFn C) ∧
       (∀ k,RepresentsVector (A' k) (c k)) ∧ (∀ k,VectorCanonical (A' k)) ∧
       (∀ k,RepresentsVector (C k) (gs c k)) := by
   obtain ⟨C,hCeq,hC⟩ := forall2_ofFn_left (gsMatrix (List.ofFn A)) (gs b) (gsMatrix_rep b hb A hA)
   obtain ⟨c,A',hpass,hexec,hA',hcan'⟩ := fullSizeCode_correct b hb A C hA hC hcan n le_rfl
   refine ⟨c,A',C,hpass,?_,hA',hcan',?_⟩
   · simpa only [sizePassCode,sizePassInitialize,List.length_ofFn,hCeq] using hexec
   · intro k
     rw [pass_gs hpass k]
     exact hC k

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLLovaszQueryCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLFindBadCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.NaturalProductCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLSwapCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds
variable {α : Type} [Coding α]

theorem swapAdjacent_ofFn {n : ℕ} (a : α) (A : Fin n → α) (i : Fin n) (hi : i.val+1< n) :
     swapAdjacent a (i.val,List.ofFn A)=
       List.ofFn (A ∘ Equiv.swap i (⟨i.val+1,hi⟩:Fin n)) := by
   let j : Fin n := ⟨i.val+1,hi⟩
   have hij : i≠j := by intro he; have hh:=congrArg Fin.val he; dsimp [j] at hh; omega
   have hfirst : swapFirst a (i.val,List.ofFn A)=List.ofFn (Function.update A i (A j)) := by
     change replaceList a (List.ofFn A,(i.val,((List.ofFn A).drop (i.val+1)).headD a))=_
     rw [lookup_ofFn_default A j a,replaceList_ofFn]
   have hsecond : swapAdjacent a (i.val,List.ofFn A)=
       List.ofFn (Function.update (Function.update A i (A j)) j (A i)) := by
     change replaceList a (swapFirst a (i.val,List.ofFn A),(i.val+1,((List.ofFn A).drop i.val).headD a))=_
     rw [hfirst,lookup_ofFn_default,replaceList_ofFn a _ j]
   rw [hsecond]
   congr 1
   change Function.update (Function.update A i (A j)) j (A i)=A ∘ Equiv.swap i j
   funext k
   by_cases hki : k=i
   · subst k
     simp [Function.update_self,Function.update_of_ne hij,Function.comp_apply]
   · by_cases hkj : k=j
     · subst k
       simp [Function.update_self,Function.comp_apply]
     · simp [Function.update_of_ne hki,Function.update_of_ne hkj,Function.comp_apply,
         Equiv.swap_apply_of_ne_of_ne hki hkj]

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLRoundCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLLovaszQueryMath
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.LLLBounds

 theorem gs_lovasz_square {n : ℕ} (b : Fin n → Vec n) (i j : Fin n) (hij : i≠j) :
     ‖gs b j+mu b j i • gs b i‖^2=‖gs b j‖^2+(mu b j i)^2*‖gs b i‖^2 := by
   rw [norm_add_sq_real]
   simp only [inner_smul_right,GS.gs_orth b hij.symm,mul_zero,add_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

 theorem cond119_scalar {n : ℕ} (b : Fin n → Vec n) (i : Fin n) (hi : i.val+1< n) :
     Cond119 b (i.val+2) ↔
       ‖gs b ⟨i.val+1,hi⟩‖^2+(mu b ⟨i.val+1,hi⟩ i)^2*‖gs b i‖^2<
         (3/4:ℝ)*‖gs b i‖^2 := by
   let j : Fin n := ⟨i.val+1,hi⟩
   have hij : i≠j := by intro he; have:=congrArg Fin.val he; dsimp [j] at this; omega
   have he := gs_lovasz_square b i j hij
   have h1 : i.val+2-1=i.val+1 := by omega
   have h2 : i.val+2-2=i.val := by omega
   constructor
   · rintro ⟨hk,hbad⟩
     have hh : ‖gs b j+mu b j i • gs b i‖^2<(3/4:ℝ)*‖gs b i‖^2 := by simpa only [h1,h2] using hbad
     rwa [he] at hh
   · intro hbad
     refine ⟨⟨by omega,by omega⟩,?_⟩
     have hh : ‖gs b j+mu b j i • gs b i‖^2<(3/4:ℝ)*‖gs b i‖^2 := by rwa [he]
     simpa only [h1,h2] using hh

end EdgeSublinearMWIS.Main.LLLBounds
namespace EdgeSublinearMWIS.Main.RawStack
open LLLBounds

 theorem lovaszQuery_correct {n : ℕ} (b : Fin n → Vec n) (hb : LinearIndependent ℝ b)
     (A G : Fin n → SignedVector) (hA : ∀ i,RepresentsVector (A i) (b i))
     (hG : ∀ i,RepresentsVector (G i) (gs b i))
     (i : Fin n) (hi : i.val+1< n) :
     lovaszQuery (i.val,(List.ofFn A,List.ofFn G))=true ↔ Cond119 b (i.val+2) := by
   let j : Fin n := ⟨i.val+1,hi⟩
   let m := gsCoefficient (A j,G i)
   let P := signedDot (G i,G i)
   let N := signedDot (G j,G j)
   have hdata : lovaszQueryData (i.val,(List.ofFn A,List.ofFn G))=(m,(P,N)) := by
     dsimp only [lovaszQueryData,m,P,N]
     rw [lookup_ofFn_default A j [],lookup_ofFn_default G i [],lookup_ofFn_default G j []]
   have hm := coefficient_represents (hA j) (hG i) (InnerProductSpace.gramSchmidt_ne_zero i hb)
   have hp := represents_dot (hG i) (hG i)
   have hn := represents_dot (hG j) (hG j)
   have hp0 : (0:ℚ)≤ signedFractionValue P := by
     have h : (0:ℝ)≤(signedFractionValue P:ℝ) := by rw [hp.2]; exact real_inner_self_nonneg
     exact_mod_cast h
   have hn0 : (0:ℚ)≤ signedFractionValue N := by
     have h : (0:ℝ)≤(signedFractionValue N:ℝ) := by rw [hn.2]; exact real_inner_self_nonneg
     exact_mod_cast h
   have hmval : (signedFractionValue m:ℝ)=mu b j i := hm.2
   have hpval : (signedFractionValue P:ℝ)=‖gs b i‖^2 := hp.2.trans (real_inner_self_eq_norm_sq _)
   have hnval : (signedFractionValue N:ℝ)=‖gs b j‖^2 := hn.2.trans (real_inner_self_eq_norm_sq _)
   change lovaszBad (lovaszQueryData (i.val,(List.ofFn A,List.ofFn G)))=true ↔_
   rw [hdata,lovaszBad_correct (m,(P,N)) hm.1 hp.1 hn.1 hp0 hn0,cond119_scalar b i hi]
   change signedFractionValue N+(signedFractionValue m)^2*signedFractionValue P<(3/4:ℚ)*signedFractionValue P ↔
     ‖gs b j‖^2+(mu b j i)^2*‖gs b i‖^2<(3/4:ℝ)*‖gs b i‖^2
   rw [← hmval,← hpval,← hnval]
   have hcast : (((signedFractionValue N+(signedFractionValue m)^2*signedFractionValue P):ℚ):ℝ)<
       ((((3/4:ℚ)*signedFractionValue P):ℚ):ℝ) ↔
       signedFractionValue N+(signedFractionValue m)^2*signedFractionValue P<(3/4:ℚ)*signedFractionValue P := Rat.cast_lt
   simpa only [Rat.cast_add,Rat.cast_pow,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using hcast.symm

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLFindBadMath
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

 theorem badList_mem (s : WordBasisState) (i : ℕ) :
     i∈badList s ↔ i< s.1.length-1 ∧ lovaszQuery (i,s)=true := by
   simp [badList]

 theorem findBadCode_member (s : WordBasisState) (h : (findBadCode s).1=true) :
     (findBadCode s).2∈badList s := by
   cases hs : badList s with
   | nil => simp [findBadCode,hs] at h
   | cons a xs => simp [findBadCode,hs]

 theorem findBadCode_empty (s : WordBasisState) (h : (findBadCode s).1=false) : badList s=[] := by
   cases hs : badList s with
   | nil => rfl
   | cons a xs => simp [findBadCode,hs] at h

 theorem findBadCode_some {n : ℕ} (b : Fin n → Vec n) (hb : LinearIndependent ℝ b)
     (A G : Fin n → SignedVector) (hA : ∀ i,RepresentsVector (A i) (b i))
     (hG : ∀ i,RepresentsVector (G i) (gs b i))
     (h : (findBadCode (List.ofFn A,List.ofFn G)).1=true) :
     let k := (findBadCode (List.ofFn A,List.ofFn G)).2
     k+1< n ∧ Cond119 b (k+2) := by
   let s := (List.ofFn A,List.ofFn G)
   let k := (findBadCode s).2
   have hmem := (badList_mem s k).mp (findBadCode_member s h)
   have hk : k+1< n := by
     have hh : k< n-1 := by simpa only [s,List.length_ofFn] using hmem.1
     omega
   refine ⟨hk,?_⟩
   exact (lovaszQuery_correct b hb A G hA hG ⟨k,by omega⟩ hk).mp hmem.2

 theorem findBadCode_none {n : ℕ} (b : Fin n → Vec n) (hb : LinearIndependent ℝ b)
     (A G : Fin n → SignedVector) (hA : ∀ i,RepresentsVector (A i) (b i))
     (hG : ∀ i,RepresentsVector (G i) (gs b i))
     (hsmall : ∀ i j : Fin n,j< i → |mu b i j|≤(1/2:ℝ))
     (h : (findBadCode (List.ofFn A,List.ofFn G)).1=false) : IsReduced b := by
   have hempty := findBadCode_empty (List.ofFn A,List.ofFn G) h
   refine ⟨hsmall,?_⟩
   intro i hi
   let p : Fin n := ⟨i,by omega⟩
   let j : Fin n := ⟨i+1,hi⟩
   have hnot : ¬Cond119 b (i+2) := by
     intro hbad
     have hquery := (lovaszQuery_correct b hb A G hA hG p hi).mpr hbad
     have hmem : i∈badList (List.ofFn A,List.ofFn G) := by
       apply (badList_mem _ _).mpr
       exact ⟨by simp only [List.length_ofFn]; omega,hquery⟩
     rw [hempty] at hmem
     exact List.not_mem_nil hmem
   have hpj : p≠j := by intro he; have hh:=congrArg Fin.val he; dsimp [p,j] at hh; omega
   change (3/4:ℝ)*‖gs b p‖^2≤‖gs b j+mu b j p • gs b p‖^2
   rw [LLLBounds.gs_lovasz_square b p j hpj]
   exact le_of_not_gt (fun hbad => hnot ((LLLBounds.cond119_scalar b p hi).mpr hbad))

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLReducedNormBound
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.LLLBounds

 theorem gram_succ_formula {n : ℕ} (b : Fin n → Vec n) (hb : LinearIndependent ℝ b)
     (m : ℕ) (hm : m+1≤ n) :
     LLLFactor.Reduction.gram b (m+1)=LLLFactor.Reduction.gram b m*‖gs b ⟨m,by omega⟩‖^2 := by
   rw [((gram_eq_prod_gs b hb).1 (m+1) hm).1,
     ((gram_eq_prod_gs b hb).1 m (by omega)).1,Fin.prod_univ_castSucc]
   congr 1

 theorem gs_sq_upper {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
     (hb : LinearIndependent ℝ (embed B)) (R : ℝ)
     (hR : ∀ i≤ n, LLLFactor.Reduction.gram (embed B) i≤ R) (j : Fin n) :
     ‖gs (embed B) j‖^2≤ R := by
   have hg1 := gram_ge_one B hb j.val (by omega)
   have hg2 := hR (j.val+1) (by omega)
   rw [gram_succ_formula (embed B) hb j.val (by omega)] at hg2
   have hn : 0≤‖gs (embed B) j‖^2 := sq_nonneg _
   nlinarith

 theorem orthogonal_sum_norm {ι : Type} {n : ℕ} (s : Finset ι) (v : ι → Vec n)
     (h : ∀ i∈s, ∀ j∈s, i≠j → inner ℝ (v i) (v j)=0) :
     ‖∑ i∈s,v i‖^2=∑ i∈s,‖v i‖^2 := by
   rw [← real_inner_self_eq_norm_sq,sum_inner]
   apply Finset.sum_congr rfl
   intro i hi
   rw [inner_sum,Finset.sum_eq_single_of_mem i hi,real_inner_self_eq_norm_sq]
   intro j hj hji
   exact h i hi j hj hji.symm

 theorem norm_sq_decompose {n : ℕ} (b : Fin n → Vec n) (i : Fin n) :
     ‖b i‖^2=‖gs b i‖^2+∑ j∈Finset.Iio i, (mu b i j)^2*‖gs b j‖^2 := by
   rw [GS.b_eq b i,norm_add_sq_real]
   have horth : inner ℝ (gs b i) (∑ j∈Finset.Iio i, mu b i j • gs b j)=0 := by
     rw [inner_sum]
     apply Finset.sum_eq_zero
     intro j hj
     rw [real_inner_smul_right,GS.gs_orth b (Finset.mem_Iio.mp hj).ne',mul_zero]
   rw [horth,mul_zero,add_zero]
   congr 1
   rw [orthogonal_sum_norm]
   · apply Finset.sum_congr rfl
     intro j hj
     rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
   · intro j hj k hk hne
     rw [inner_smul_left,inner_smul_right,GS.gs_orth b hne]
     simp

end EdgeSublinearMWIS.Main.LLLBounds
end


-- Solutions.LLLFullSwap
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.LLLBounds

theorem swap_case {n : ℕ} {b d c : Fin n → Vec n} {k : ℕ}
     (hb : LinearIndependent ℝ b) (hpass : SizePass n b d)
     (hk : 2≤ k ∧ k≤ n) (hbad : Cond119 d k)
     (hc : c=d ∘ Equiv.swap (⟨k-2,by omega⟩:Fin n) ⟨k-1,by omega⟩) :
     Case1 (d,k) (c,k-1) := by
   refine ⟨hk,d,?_,hbad,hc,rfl⟩
   unfold Achieve118
   rw [dif_pos hk]
   left
   refine ⟨?_,rfl⟩
   exact pass_mu hpass hb ⟨k-1,by omega⟩ ⟨k-2,by omega⟩ (by simp; omega) (by change k-2< k-1; omega)

 theorem fullSwap_properties {n : ℕ} {b c : Fin n → Vec n}
     (hb : LinearIndependent ℝ b) (h : FullSwap b c) :
     LinearIndependent ℝ c ∧ latticeOf c=latticeOf b ∧
       potD c<(3/4:ℝ)*potD b ∧
       LLLFactor.Reduction.gram c n=LLLFactor.Reduction.gram b n := by
   obtain ⟨d,hpass,k,hk,hbad,hc⟩ := h
   have hd := pass_basis hpass hb
   have hcase := swap_case hb hpass hk hbad hc
   have hs := step_preserves_basis d c k (k-1) hd.1 (Or.inl hcase)
   have hp := (potD_case1_lt d c k (k-1) hd.1).1 hcase
   have hpot : potD d=potD b := by
     unfold potD
     apply Finset.prod_congr rfl
     intro i hi
     exact pass_gram hpass hb i (by have h:=Finset.mem_Ioo.mp hi; omega)
   refine ⟨hs.1,hs.2.trans hd.2,?_,?_⟩
   · simpa only [hpot] using hp.2.2
   · exact (hp.2.1 n le_rfl (by omega)).trans (pass_gram hpass hb n le_rfl)

 theorem fullSwap_integral {n : ℕ} {b c : Fin n → Vec n}
     (hb : IntegralRows b) (h : FullSwap b c) : IntegralRows c := by
   obtain ⟨d,hpass,k,hk,hbad,hc⟩ := h
   obtain ⟨B,hB⟩ := pass_integral hpass hb
   rw [hc,hB]
   exact ⟨B ∘ Equiv.swap _ _,rfl⟩

end EdgeSublinearMWIS.Main.LLLBounds
end


-- Solutions.LLLRoundMath
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open LLLBounds

 theorem finishPass_continue (s : WordBasisState) (h : (findBadCode s).1=true) :
     finishPass s=(false,swapAdjacent [] ((findBadCode s).2,s.1)) := by
   unfold finishPass finishWithBad
   rw [h]
   rfl
 theorem finishPass_done (s : WordBasisState) (h : (findBadCode s).1=false) :
     finishPass s=(true,s.1) := by
   unfold finishPass finishWithBad
   rw [h]
   rfl

 theorem basisRound_correct {n : ℕ} (b : Fin n → Vec n) (hb : LinearIndependent ℝ b)
     (A : Fin n → SignedVector) (hA : ∀ i,RepresentsVector (A i) (b i))
     (hcan : ∀ i,VectorCanonical (A i)) :
     (∃ (c : Fin n → Vec n) (A' : Fin n → SignedVector),
       basisRound (List.ofFn A)=(true,List.ofFn A') ∧ SizePass n b c ∧ IsReduced c ∧
       (∀ k,RepresentsVector (A' k) (c k)) ∧ (∀ k,VectorCanonical (A' k))) ∨
     (∃ (c : Fin n → Vec n) (A' : Fin n → SignedVector),
       basisRound (List.ofFn A)=(false,List.ofFn A') ∧ FullSwap b c ∧
       (∀ k,RepresentsVector (A' k) (c k)) ∧ (∀ k,VectorCanonical (A' k))) := by
   obtain ⟨d,A1,G,hpass,hexec,hA1,hcan1,hgs⟩ := sizePassCode_correct b hb A hA hcan
   have hd := (pass_basis hpass hb).1
   let s : WordBasisState := (List.ofFn A1,List.ofFn G)
   cases hflag : (findBadCode s).1 with
   | false =>
     left
     have hsmall : ∀ i j : Fin n,j< i → |mu d i j|≤(1/2:ℝ) :=
       fun i j hji => pass_mu hpass hb i j i.isLt hji
     have hred := findBadCode_none d hd A1 G hA1 hgs hsmall hflag
     refine ⟨d,A1,?_,hpass,hred,hA1,hcan1⟩
     rw [basisRound,hexec,finishPass_done s hflag]
   | true =>
     right
     let k := (findBadCode s).2
     have hbad := findBadCode_some d hd A1 G hA1 hgs hflag
     have hk : k+1< n := hbad.1
     let p : Fin n := ⟨k,by omega⟩
     let q : Fin n := ⟨k+1,hk⟩
     let c := d ∘ Equiv.swap p q
     let A' := A1 ∘ Equiv.swap p q
     have hfull : FullSwap b c := by
       refine ⟨d,hpass,k+2,⟨by omega,by omega⟩,hbad.2,?_⟩
       simp only [show k+2-2=k by omega,show k+2-1=k+1 by omega]
       rfl
     refine ⟨c,A',?_,hfull,?_,?_⟩
     · rw [basisRound,hexec,finishPass_continue s hflag]
       change (false,swapAdjacent [] (k,List.ofFn A1))=(false,List.ofFn A')
       rw [swapAdjacent_ofFn [] A1 p hk]
     · intro j
       exact hA1 (Equiv.swap p q j)
     · intro j
       exact hcan1 (Equiv.swap p q j)

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLPassNorm
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.LLLBounds

 theorem pass_other {n : ℕ} {m : ℕ} {b c : Fin n → Vec n}
     (h : SizePass m b c) : ∀ j,m≤ j.val → c j=b j := by
   induction h with
   | zero b => intro j hj; rfl
   | succ m hm b c d prior row ih =>
     intro j hj
     have hne : j≠(⟨m,hm⟩:Fin n) := by intro he; have:=congrArg Fin.val he; simp at this; omega
     rw [row_other row j hne,ih j (by omega)]

 theorem one_row_size_norm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
     (hb : LinearIndependent ℝ (embed B)) (R : ℝ) (hR : 0≤ R)
     (hG : ∀ k≤ n, LLLFactor.Reduction.gram (embed B) k≤ R) (i : Fin n)
     (hsmall : ∀ j< i,|mu (embed B) i j|≤(1/2:ℝ)) :
     ‖embed B i‖^2≤(n+1)*R := by
   rw [norm_sq_decompose]
   have hgs := gs_sq_upper B hb R hG i
   have hs : (∑ j∈Finset.Iio i, (mu (embed B) i j)^2*‖gs (embed B) j‖^2)≤ n*R := by
     calc
       _≤∑ _j∈Finset.Iio i,R := by
         apply Finset.sum_le_sum
         intro j hj
         have hm := hsmall j (Finset.mem_Iio.mp hj)
         have hma : (mu (embed B) i j)^2≤1 := by
           have hh := abs_le.mp hm
           nlinarith [sq_nonneg (mu (embed B) i j)]
         have hgj := gs_sq_upper B hb R hG j
         exact (mul_le_mul_of_nonneg_right hma (sq_nonneg _)).trans (by simpa using hgj)
       _=(Finset.Iio i).card*R := by simp
       _≤ n*R := mul_le_mul_of_nonneg_right (by
         exact_mod_cast (show (Finset.Iio i).card≤ n from by simpa using (Finset.card_le_card (Finset.subset_univ (Finset.Iio i))))) hR
   nlinarith

 theorem one_row_norm {n : ℕ} (b : Fin n → Vec n)
     (hb : LinearIndependent ℝ b) (hint : IntegralRows b) (R : ℝ) (hR : 1≤ R)
     (hG : ∀ k≤ n, LLLFactor.Reduction.gram b k≤ R) (i : Fin n)
     (hsmall : ∀ j< i,|mu b i j|≤(1/2:ℝ)) :
     ‖b i‖≤(n+1)*(R+1) := by
   obtain ⟨B,rfl⟩ := hint
   have hh := one_row_size_norm B hb R (by linarith) hG i hsmall
   let S : ℝ := (n+1)*(R+1)
   have hn : (1:ℝ)≤ n+1 := by have h0 : (0:ℝ)≤ n := Nat.cast_nonneg _; linarith
   have hS : 1≤ S := by dsimp [S]; nlinarith
   have hSR : (n+1:ℝ)*R≤ S := by dsimp [S]; nlinarith
   change ‖embed B i‖≤ S
   nlinarith [norm_nonneg (embed B i)]

 theorem pass_prefix_norm {n : ℕ} {m : ℕ} {b c : Fin n → Vec n}
     (h : SizePass m b c) (hb : LinearIndependent ℝ b) (hint : IntegralRows b)
     (R : ℝ) (hR : 1≤ R) (hG : ∀ k≤ n, LLLFactor.Reduction.gram b k≤ R)
     (hstart : ∀ i,‖b i‖≤(n+1)*(R+1)) :
     ∀ i,‖c i‖≤(n+1)*(R+1) := by
   intro i
   by_cases hi : i.val< m
   · have hGc : ∀ k≤ n, LLLFactor.Reduction.gram c k≤ R := by
       intro k hk
       rw [pass_gram h hb k hk]
       exact hG k hk
     exact one_row_norm c (pass_basis h hb).1 (pass_integral h hint) R hR hGc i
       (fun j hj => pass_mu h hb i j hi hj)
   · rw [pass_other h i (by omega)]
     exact hstart i

end EdgeSublinearMWIS.Main.LLLBounds
end


-- Solutions.LLLUniformTrace
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.LLLBounds

 theorem fullSwap_gram_le {n : ℕ} {b c : Fin n → Vec n}
     (hb : LinearIndependent ℝ b) (h : FullSwap b c) (i : ℕ) (hi : i≤ n) :
     LLLFactor.Reduction.gram c i≤ LLLFactor.Reduction.gram b i := by
   obtain ⟨d,hpass,k,hk,hbad,hc⟩ := h
   have hd := (pass_basis hpass hb).1
   have hcase := swap_case hb hpass hk hbad hc
   have hp := (potD_case1_lt d c k (k-1) hd).1 hcase
   have hsame := pass_gram hpass hb i hi
   by_cases he : i=k-1
   · rw [he]
     have hpos := ((gram_eq_prod_gs d hd).1 (k-1) (by omega)).2
     have hbound : LLLFactor.Reduction.gram c (k-1)≤ LLLFactor.Reduction.gram d (k-1) := by linarith [hp.1]
     exact hbound.trans_eq (pass_gram hpass hb (k-1) (by omega))
   · exact (hp.2.1 i hi he).le.trans_eq hsame

theorem fullSwap_norm {n : ℕ} {b c : Fin n → Vec n}
     (h : FullSwap b c) (hb : LinearIndependent ℝ b) (hint : IntegralRows b)
     (R : ℝ) (hR : 1≤ R) (hG : ∀ k≤ n,LLLFactor.Reduction.gram b k≤ R)
     (hstart : ∀ i,‖b i‖≤(n+1)*(R+1)) : ∀ i,‖c i‖≤(n+1)*(R+1) := by
   obtain ⟨d,hpass,k,hk,hbad,hc⟩ := h
   have hd := pass_prefix_norm hpass hb hint R hR hG hstart
   intro i
   rw [hc]
   exact hd _

end EdgeSublinearMWIS.Main.LLLBounds
end


-- Solutions.LLLLoopInvariant
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.LLLBounds

 theorem integral_gram_ge_one {n : ℕ} (b : Fin n → Vec n)
     (hb : LinearIndependent ℝ b) (hint : IntegralRows b) (k : ℕ) (hk : k≤ n) :
     1≤ LLLFactor.Reduction.gram b k := by
   obtain ⟨B,rfl⟩ := hint
   exact gram_ge_one B hb k hk

theorem invariant_pass {n H : ℕ} {original b c : Fin n → Vec n}
     (hb : BasisInvariant original H b) (h : SizePass n b c) : BasisInvariant original H c := by
   refine ⟨(pass_basis h hb.linear).1,pass_integral h hb.integral,
     (pass_basis h hb.linear).2.trans hb.lattice,?_,?_⟩
   · intro k hk
     rw [pass_gram h hb.linear k hk]
     exact hb.gram k hk
   · exact pass_prefix_norm h hb.linear hb.integral (2^H) (one_le_pow₀ (by norm_num))
       (fun k hk => (hb.gram k hk).2) hb.norm

 theorem invariant_swap {n H : ℕ} {original b c : Fin n → Vec n}
     (hb : BasisInvariant original H b) (h : FullSwap b c) : BasisInvariant original H c := by
   have hc := fullSwap_properties hb.linear h
   have hint := fullSwap_integral hb.integral h
   refine ⟨hc.1,hint,hc.2.1.trans hb.lattice,?_,?_⟩
   · intro k hk
     exact ⟨integral_gram_ge_one c hc.1 hint k hk,
       (fullSwap_gram_le hb.linear h k hk).trans (hb.gram k hk).2⟩
   · exact fullSwap_norm h hb.linear hb.integral (2^H) (one_le_pow₀ (by norm_num))
       (fun k hk => (hb.gram k hk).2) hb.norm

end EdgeSublinearMWIS.Main.LLLBounds
namespace EdgeSublinearMWIS.Main.RawStack
open LLLBounds

theorem reductionGood_initial {n H : ℕ} (b : Fin n → Vec n)
     (hb : BasisInvariant b H b) (A : Fin n → SignedVector)
     (hA : ∀ k,RepresentsVector (A k) (b k)) (hcan : ∀ k,VectorCanonical (A k)) :
     ReductionGood b H 0 (false,List.ofFn A) := by
   refine ⟨b,A,rfl,hA,hcan,hb,?_,?_⟩
   · intro h
     simp at h
   · intro h
     exact .zero

 theorem reductionGood_step {n H t : ℕ} {original : Fin n → Vec n} {s : ReductionState}
     (h : ReductionGood original H t s) : ReductionGood original H (t+1) (reductionBody s) := by
   obtain ⟨b,A,hword,hA,hcan,hbasis,hred,htrace⟩ := h
   cases hflag : s.1 with
   | true =>
     have hbody : reductionBody s=s := by simp only [reductionBody,hflag,if_true]
     rw [hbody]
     refine ⟨b,A,hword,hA,hcan,hbasis,hred,?_⟩
     intro hh
     rw [hflag] at hh
     cases hh
   | false =>
     have hbody : reductionBody s=basisRound (List.ofFn A) := by
       simp only [reductionBody,hflag,Bool.false_eq_true,if_false,reductionActive,Function.comp_apply,hword]
     rw [hbody]
     rcases basisRound_correct b hbasis.linear A hA hcan with hdone|hmore
     · obtain ⟨c,A',hexec,hpass,hreduced,hA',hcan'⟩ := hdone
       rw [hexec]
       refine ⟨c,A',rfl,hA',hcan',invariant_pass hbasis hpass,fun _ => hreduced,?_⟩
       intro hh
       cases hh
     · obtain ⟨c,A',hexec,hswap,hA',hcan'⟩ := hmore
       rw [hexec]
       refine ⟨c,A',rfl,hA',hcan',invariant_swap hbasis hswap,?_,?_⟩
       · intro hh
         cases hh
       · intro hh
         exact .succ (htrace hflag) hswap

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLLoopCorrect
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.LLLBounds

end EdgeSublinearMWIS.Main.LLLBounds
namespace EdgeSublinearMWIS.Main.RawStack
open LLLBounds

 theorem reductionGood_iterate {n H : ℕ} {b : Fin n → Vec n} {s : ReductionState}
     (h : ReductionGood b H 0 s) : ∀ t,ReductionGood b H t (reductionBody^[t] s) := by
   intro t
   induction t with
   | zero => exact h
   | succ t ih => rw [Function.iterate_succ_apply']; exact reductionGood_step ih

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLBitGrowthPower
noncomputable section

open scoped Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.LLLBounds

end EdgeSublinearMWIS.Main.LLLBounds
end


-- Solutions.IntegerBasisWordBounds
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds LLLBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLRowWordBudget
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds LLLBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.PolynomialPipelineClock
noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RuntimeMath

end EdgeSublinearMWIS.Main.RuntimeMath
end


-- Solutions.LLLRoundClock
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds LLLBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLBodyClock
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds LLLBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLLoopClock
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds LLLBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLInitialInvariant
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.LLLBounds

 theorem integer_row_norm {n L : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
     (hB : ∀ i j,|B i j|≤(2:ℤ)^L) (i : Fin n) : ‖embed B i‖≤ n*(2:ℝ)^L := by
   have hnorm : ‖embed B i‖^2≤(n:ℝ)*((2:ℝ)^L)^2 := by
     rw [EuclideanSpace.real_norm_sq_eq]
     calc
       _≤∑ _j : Fin n,((2:ℝ)^L)^2 := by
         apply Finset.sum_le_sum
         intro j hj
         have hh : |(B i j:ℝ)|≤(2:ℝ)^L := by exact_mod_cast hB i j
         have hv := abs_le.mp hh
         change (B i j:ℝ)^2≤((2:ℝ)^L)^2
         nlinarith
       _=_ := by simp
   have hn : (1:ℝ)≤ n := by exact_mod_cast (show 1≤ n by have hh:=i.isLt; omega)
   have hn2 : (n:ℝ)≤(n:ℝ)^2 := by nlinarith
   have hprod := mul_le_mul_of_nonneg_right hn2 (sq_nonneg ((2:ℝ)^L))
   have hN : (0:ℝ)≤ n*(2:ℝ)^L := by positivity
   nlinarith [norm_nonneg (embed B i)]

 theorem initial_basis_invariant {n L H : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
     (hb : LinearIndependent ℝ (embed B)) (hB : ∀ i j,|B i j|≤(2:ℤ)^L)
     (hL : L≤ H) (hJ : n*n+(n+2*L)*n≤ H) (hP : n*(n*n+(n+2*L)*n)≤ H) :
     BasisInvariant (embed B) H (embed B) ∧ potD (embed B)≤(2:ℝ)^H := by
   refine ⟨⟨hb,⟨B,rfl⟩,rfl,?_,?_⟩,?_⟩
   · intro k hk
     exact ⟨gram_ge_one B hb k hk,(gram_initial_upper B hB k hk).trans
       (pow_le_pow_right₀ (by norm_num) hJ)⟩
   · intro i
     have hn := integer_row_norm B hB i
     have hpow : (2:ℝ)^L≤(2:ℝ)^H := pow_le_pow_right₀ (by norm_num) hL
     calc
       _≤(n:ℝ)*(2:ℝ)^L := hn
       _≤(n:ℝ)*(2:ℝ)^H := mul_le_mul_of_nonneg_left hpow (by positivity)
       _≤(n+1:ℝ)*((2:ℝ)^H+1) := by
         have hp : (0:ℝ)≤2^H := by positivity
         have hn0 : (0:ℝ)≤ n := Nat.cast_nonneg _
         nlinarith
   · exact (potential_initial_upper B hb hB).trans (pow_le_pow_right₀ (by norm_num) hP)

theorem encoded_exponent_bounds (S n L : ℕ) (hn : n≤ S) (hL : L≤ S) :
     L≤ encodedExponent S ∧ n*n+(n+2*L)*n≤ encodedExponent S ∧
       n*(n*n+(n+2*L)*n)≤ encodedExponent S := by
   have hS2 := Nat.mul_le_mul hn hn
   have hLn := Nat.mul_le_mul hL hn
   have hJ : n*n+(n+2*L)*n≤4*S^2 := by nlinarith
   have hp2 : S^2≤(S+1)^5 := (Nat.pow_le_pow_left (Nat.le_succ S) 2).trans
     (Nat.pow_le_pow_right (by omega : 1≤ S+1) (by omega))
   have hp3 : S^3≤(S+1)^5 := (Nat.pow_le_pow_left (Nat.le_succ S) 3).trans
     (Nat.pow_le_pow_right (by omega : 1≤ S+1) (by omega))
   have hp1 : S≤(S+1)^5 := by
     calc
       S≤ S+1 := Nat.le_succ S
       _≤(S+1)^5 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1≤ S+1) (by omega : 1≤5)
   have hpot := Nat.mul_le_mul hn hJ
   have hEq : S*(4*S^2)=4*S^3 := by ring
   rw [hEq] at hpot
   dsimp [encodedExponent]
   constructor
   · nlinarith
   constructor <;> nlinarith

end EdgeSublinearMWIS.Main.LLLBounds
end


-- Solutions.StreamParserIteration
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]
end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.SparsePathParser
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.MatrixRowsParser
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLBitProgramCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds LLLBounds

 
end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.IntegerMatrixEncoding
noncomputable section

open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 
 theorem integerCode_bits (z : ℤ) : (integerCode z).bits=encodeRat (z:ℚ) := by
   simp [integerCode,RationalCode.bits,encodeRat]
 theorem integerCode_value (z : ℤ) : (integerCode z).value=(z:ℚ) := by simp [integerCode,RationalCode.value]
 theorem integerCode_den (z : ℤ) : 0< value (codeWords (integerCode z)).2.2 := by
   change 0< value (natBits 1)
   rw [value_natBits]
   omega
 theorem integerCode_canonical (z : ℤ) : SignedCanonical (codeWords (integerCode z)) := by
   change signedReduced (codeWords (integerCode z))=codeWords (integerCode z)
   rw [signedReduced_canonical _ (integerCode_den z),signedFractionValue_code,integerCode_value]
   simp only [Rat.num_intCast,Rat.den_intCast,codeWords,integerCode]
   rfl

theorem integerWords_rep {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
     ∀ i,RepresentsVector (integerWords B i) (LLLBounds.embed B i) := by
   intro i
   refine ⟨fun j => codeWords (integerCode (B i j)),rfl,fun j => integerCode_den _,?_⟩
   intro j
   rw [signedFractionValue_code,integerCode_value,Rat.cast_intCast]
   rfl
 theorem integerWords_canonical {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
     ∀ i,VectorCanonical (integerWords B i) := by
   intro i s hs
   obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hs
   exact integerCode_canonical _

 theorem integerMatrixInput_length {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
     (integerMatrixInput B).length=(encodeNat n).length+∑ i,∑ j,(encodeRat (B i j:ℚ)).length := by
   simp [integerMatrixInput,List.length_flatten,List.map_ofFn,List.sum_ofFn]
 theorem integer_encoding_positive (z : ℤ) : 1≤(encodeRat (z:ℚ)).length := by
   simp only [encodeRat,Rat.num_intCast,Rat.den_intCast,encodeInt,List.length_append,List.length_singleton]
   omega
 theorem integerMatrixInput_order {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : n≤(integerMatrixInput B).length := by
   have hh : n*n≤∑ i,∑ j,(encodeRat (B i j:ℚ)).length := by
     calc
       n*n=∑ _i : Fin n,∑ _j : Fin n,1 := by simp
       _≤ _ := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => integer_encoding_positive _))
   rw [integerMatrixInput_length]
   have hn : n≤ n*n := Nat.le_mul_self n
   omega
 theorem integerMatrixInput_entries {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
     ∀ i j,|B i j|≤(2:ℤ)^((integerMatrixInput B).length) := by
   intro i j
   have hlocal : (natBits (B i j).natAbs).length≤(encodeRat (B i j:ℚ)).length := by
     simp only [encodeRat,Rat.num_intCast,Rat.den_intCast,encodeInt,encodeNat,
       List.length_append,List.length_replicate,List.length_singleton]
     omega
   have hi : (encodeRat (B i j:ℚ)).length≤∑ k,∑ l,(encodeRat (B k l:ℚ)).length := by
     have h1 : (encodeRat (B i j:ℚ)).length≤∑ l,(encodeRat (B i l:ℚ)).length :=
       Finset.single_le_sum (f := fun l : Fin n => (encodeRat (B i l:ℚ)).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
     have h2 : (∑ l,(encodeRat (B i l:ℚ)).length)≤∑ k,∑ l,(encodeRat (B k l:ℚ)).length :=
       Finset.single_le_sum (f := fun k : Fin n => ∑ l,(encodeRat (B k l:ℚ)).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
     exact h1.trans h2
   have hwhole : (natBits (B i j).natAbs).length≤(integerMatrixInput B).length := by
     rw [integerMatrixInput_length]
     omega
   have hv := (value_lt (natBits (B i j).natAbs)).le
   rw [value_natBits] at hv
   have hbound := hv.trans (Nat.pow_le_pow_right (by omega : 1≤2) hwhole)
   have hc : ((B i j).natAbs:ℤ)≤(2:ℤ)^((integerMatrixInput B).length) := by exact_mod_cast hbound
   simpa only [Int.natCast_natAbs] using hc

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.MatrixRowsParserMath
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem readMatrixStep_codes (n : ℕ) (rows : List (List RationalCode))
     (hlen : ∀ row∈rows,row.length=n) (rest : List Bool) (acc : List SignedVector) :
     readMatrixStep^[rows.length] (n,(rows.flatMap (fun row => row.flatMap RationalCode.bits)++rest,acc))=
       (n,(rest,(rows.map (List.map codeWords)).reverse++acc)) := by
   induction rows generalizing acc with
   | nil => simp
   | cons row rows ih =>
     have hr := hlen row (by simp)
     have hs : ∀ a∈rows,a.length=n := by intro a ha; exact hlen a (by simp [ha])
     rw [List.length_cons,Function.iterate_succ_apply]
     simp only [List.flatMap_cons,List.append_assoc,readMatrixStep]
     rw [← hr,readMany_codes,hr]
     rw [ih hs,List.map_cons,List.reverse_cons]
     simp only [List.append_assoc,List.singleton_append]

 theorem readMatrixRows_codes (n : ℕ) (rows : List (List RationalCode))
     (hrows : rows.length=n) (hlen : ∀ row∈rows,row.length=n) (rest : List Bool) :
     readMatrixRows (n,rows.flatMap (fun row => row.flatMap RationalCode.bits)++rest)=
       (rows.map (List.map codeWords),rest) := by
   dsimp only [readMatrixRows]
   rw [← hrows,readMatrixStep_codes rows.length rows (by simpa only [hrows] using hlen)]
   simp

 theorem integerMatrixInput_rows {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
     integerMatrixInput B=encodeNat n++
       (List.ofFn (fun i => List.ofFn (fun j => integerCode (B i j)))).flatMap
         (fun row => row.flatMap RationalCode.bits) := by
   simp only [integerMatrixInput,List.flatMap_def,List.map_ofFn,Function.comp_def,integerCode_bits]

 theorem parseIntegerMatrix_correct_raw {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
     readMatrixRows (readNatural (integerMatrixInput B))=(List.ofFn (integerWords B),[]) := by
   have hn := integerMatrixInput_order B
   have hnat : n≤(integerMatrixInput B).length+1 := by omega
   rw [integerMatrixInput_rows] at hnat ⊢
   rw [readNatural_encoded n _ hnat]
   have hr := readMatrixRows_codes n
     (List.ofFn (fun i => List.ofFn (fun j => integerCode (B i j))))
     (by simp) (by intro row hrow; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrow; simp) []
   simp only [List.append_nil,List.map_ofFn] at hr
   have he : (List.ofFn (fun i => List.ofFn (fun j => integerCode (B i j)))).map (List.map codeWords)=List.ofFn (integerWords B) := by
     rw [List.map_ofFn]
     apply congrArg List.ofFn
     funext i
     change (List.ofFn (fun j => integerCode (B i j))).map codeWords=List.ofFn (fun j => codeWords (integerCode (B i j)))
     rw [List.map_ofFn]
     rfl
   rw [← he,List.map_ofFn]
   exact hr

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLBitProgramMath
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds LLLBounds

theorem parseIntegerMatrix_correct {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
     parseIntegerMatrix (integerMatrixInput B)=List.ofFn (integerWords B) :=
   congrArg Prod.fst (parseIntegerMatrix_correct_raw B)

 theorem integer_input_invariant {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
     (hb : LinearIndependent ℝ (embed B)) :
     BasisInvariant (embed B) (encodedExponent (integerMatrixInput B).length) (embed B) ∧
       potD (embed B)≤(2:ℝ)^(encodedExponent (integerMatrixInput B).length) := by
   have hs := encoded_exponent_bounds (integerMatrixInput B).length n (integerMatrixInput B).length
     (integerMatrixInput_order B) le_rfl
   exact initial_basis_invariant B hb (integerMatrixInput_entries B) hs.1 hs.2.1 hs.2.2

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.LLLBitProgramClock
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds LLLBounds

 theorem prepareReduction_integer {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
     prepareReduction (integerMatrixInput B)=
       (4*(encodedExponent (integerMatrixInput B).length+1),List.ofFn (integerWords B)) := by
   simp only [prepareReduction,parseIntegerMatrix_correct,reductionCount]

end EdgeSublinearMWIS.Main.RawStack
end
end

section
noncomputable section
open scoped Classical BigOperators
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.LLLBounds
open LLLFactor.RedBasis LLLFactor.Reduction
open OAI.ThreeMachine.StackCompiler
namespace PackingNativeLattice
set_option maxHeartbeats 900000

theorem traceBound {n : ℕ} {b c : Fin n → Vec n} {t : ℕ} (tr : FullTrace b t c)
    (hb : LinearIndependent ℝ b) :
    LinearIndependent ℝ c ∧ potD c ≤ (3/4:ℝ)^t*potD b :=by
  induction tr with
  | zero=>simp [hb]
  | succ ht hstep ih=>
    obtain ⟨li,desc⟩:=ih
    obtain ⟨li',_,dec,_⟩:=fullSwap_properties li hstep
    exact ⟨li',dec.le.trans (by rw [pow_succ];nlinarith only [mul_le_mul_of_nonneg_left desc (by norm_num : (0:ℝ) ≤ 3/4)])⟩

theorem decline (H : ℕ) : (3/4:ℝ)^(4*(H+1))*2^H < 1 :=by
  rw [pow_mul]
  have p : ((3/4:ℝ)^4)^(H+1) ≤ ((2:ℝ)⁻¹)^(H+1) :=pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ ≤ ((2:ℝ)⁻¹)^(H+1)*2^H :=mul_le_mul_of_nonneg_right p (by positivity)
    _ = (1/2:ℝ) :=by rw [pow_succ,inv_pow];field_simp
    _ < 1 :=by norm_num

theorem finished {n H : ℕ} {original : Fin n→Vec n} {s : ReductionState}
    (hb : LinearIndependent ℝ original) (pot : potD original ≤ (2:ℝ)^H)
    (h : ReductionGood original H (4*(H+1)) s) :
    ∃ (C : Matrix (Fin n) (Fin n) ℤ) (words : Fin n→SignedVector),s.2=List.ofFn words ∧
      (∀ i,RepresentsVector (words i) (embed C i)) ∧ (∀ i,VectorCanonical (words i)) ∧
      LinearIndependent ℝ (embed C) ∧ latticeOf (embed C)=latticeOf original ∧ IsReduced (embed C) :=by
  obtain ⟨b,words,hw,rep,can,inv,red,tr⟩:=h
  have flag : s.1=true :=by
    cases eq : s.1 with
    | true=>rfl
    | false=>
      have desc:=(traceBound (tr eq) hb).2
      have low : 1 ≤ potD b :=Finset.one_le_prod fun i hi => (inv.gram i (Finset.mem_Ioo.mp hi).2.le).1
      have high :=desc.trans (mul_le_mul_of_nonneg_left pot (show (0:ℝ) ≤ (3/4:ℝ)^(4*(H+1)) by positivity))
      exact False.elim ((not_lt_of_ge low) (high.trans_lt (decline H)))
  obtain ⟨C,hC⟩:=inv.integral
  subst b
  exact ⟨C,words,hw,rep,can,inv.linear,inv.lattice,red flag⟩

theorem executed {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hb : LinearIndependent ℝ (embed B)) :
    let H:=encodedExponent (integerMatrixInput B).length
    ReductionGood (embed B) H (4*(H+1)) (reductionLoop (prepareReduction (integerMatrixInput B))) :=by
  rw [prepareReduction_integer]
  apply reductionGood_iterate
  exact reductionGood_initial (embed B) (integer_input_invariant B hb).1 (integerWords B) (integerWords_rep B) (integerWords_canonical B)

theorem packed (w : List Bool) : integerLLL w=serializeMatrix (reductionLoop (prepareReduction w)).2 :=rfl
attribute [local irreducible] integerLLL reductionLoop prepareReduction integerMatrixInput encodedExponent

theorem written {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hb : LinearIndependent ℝ (embed B)) :
    ∃ (C : Matrix (Fin n) (Fin n) ℤ) (words : Fin n→SignedVector),
      integerLLL (integerMatrixInput B)=serializeMatrix (List.ofFn words) ∧
      (∀ i,RepresentsVector (words i) (embed C i)) ∧ (∀ i,VectorCanonical (words i)) ∧
      LinearIndependent ℝ (embed C) ∧ latticeOf (embed C)=latticeOf (embed B) ∧ IsReduced (embed C) :=by
  obtain ⟨C,words,hw,good⟩:=finished (n:=n) (H:=encodedExponent (integerMatrixInput B).length) (original:=embed B) (s:=reductionLoop (prepareReduction (integerMatrixInput B))) hb (integer_input_invariant B hb).2 (executed B hb)
  refine ⟨C,words,?_,good⟩
  rw [packed];exact congrArg serializeMatrix hw

theorem reducedClock :
    ∃ C q : ℕ,0 < C ∧ ∀ n (B : Matrix (Fin n) (Fin n) ℤ), LinearIndependent ℝ (embed B) →
      integerLLLRealizer.time (integerMatrixInput B) ≤ C*(volume (integerMatrixInput B)+1)^q ∧
      volume (integerLLL (integerMatrixInput B)) ≤ C*(volume (integerMatrixInput B)+1)^q ∧
      ∃ (B' : Matrix (Fin n) (Fin n) ℤ) (words : Fin n→SignedVector),
        integerLLL (integerMatrixInput B)=serializeMatrix (List.ofFn words) ∧
        (∀ i,RepresentsVector (words i) (embed B' i)) ∧ (∀ i,VectorCanonical (words i)) ∧
        LinearIndependent ℝ (embed B') ∧ latticeOf (embed B')=latticeOf (embed B) ∧ IsReduced (embed B') :=by
  obtain ⟨C,q,h,clock⟩:=EdgeSublinearMWIS.Main.integer_lll_bit_clock
  exact ⟨C,q,h,fun n B hb=>⟨(clock n B hb).1,(clock n B hb).2,written B hb⟩⟩
end PackingNativeLattice
end
end

open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.LLLBounds
open LLLFactor.RedBasis OAI.ThreeMachine.StackCompiler
theorem solution :
    ∃ C q : ℕ,0 < C ∧ ∀ n (B : Matrix (Fin n) (Fin n) ℤ), LinearIndependent ℝ (embed B) →
      integerLLLRealizer.time (integerMatrixInput B) ≤ C*(volume (integerMatrixInput B)+1)^q ∧
      volume (integerLLL (integerMatrixInput B)) ≤ C*(volume (integerMatrixInput B)+1)^q ∧
      ∃ (B' : Matrix (Fin n) (Fin n) ℤ) (words : Fin n→SignedVector),
        integerLLL (integerMatrixInput B)=serializeMatrix (List.ofFn words) ∧
        (∀ i,RepresentsVector (words i) (embed B' i)) ∧ (∀ i,VectorCanonical (words i)) ∧
        LinearIndependent ℝ (embed B') ∧ latticeOf (embed B')=latticeOf (embed B) ∧ IsReduced (embed B') := PackingNativeLattice.reducedClock
