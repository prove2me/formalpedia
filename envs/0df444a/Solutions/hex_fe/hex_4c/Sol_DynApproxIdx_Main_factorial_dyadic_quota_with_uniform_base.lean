-- Prove2me | solution 1 for DynApproxIdx.Main.factorial_dyadic_quota_with_uniform_base
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:06:53.174793+00:00
-- url     : https://prove2.me/submissions/c080ffd1-819c-499a-a87d-3b091e5de2f5

import Definitions.hex_d3.hex_e1.Def_DynApproxIdx_Main_DyadicQuantumUniform
import Theorems.hex_60.hex_e5.Thm_DynApproxIdx_Main_native_compute_factorial_dyadic_quantum

open DynApproxIdx.Main DynApproxIdx.Main.NativeDyadicQuantum

theorem solution : DyadicQuantumUniform.Spec := by
  intro A offset s k hA hk sk L h
  have twoS : 2 ≤ s := (Nat.pow_le_pow_right (by decide : 0<2) hk).trans sk
  have hpos : 0 < h := Nat.clog_pos (by decide) (by omega)
  have kh : k ≤ h := (Nat.le_log_of_pow_le (by decide) sk).trans (Nat.log_le_clog _ _)
  have L1 : 1 ≤ L := by
    calc 1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
         _ ≤ L := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast twoS)
  have limitLog : (h : ℝ) ≤ 2*L := by
    change (Nat.clog 2 s : ℝ) ≤ 2*L
    rw [←Real.natCeil_logb_natCast]
    change (⌈L⌉₊ : ℝ) ≤ 2*L
    have b := Nat.ceil_lt_add_one (show 0≤L by linarith)
    linarith only [b,L1]
  have rate : 2*(h+offset) ≤ A*(h+offset) := Nat.mul_le_mul_right _ hA
  have ratio (j : ℕ) (hj : j ≤ k) :
      (rounded (A*(h+offset)) j : ℝ)+1 ≤ 2*((A : ℝ)*((h : ℝ)+offset))^j/(j.factorial : ℝ) := by
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast (native_compute_factorial_dyadic_quantum.1.1 (A*(h+offset)) j (by omega)).2
  have hR : 0 < (h : ℝ) := by exact_mod_cast hpos
  have off : 0 ≤ (offset : ℝ)/(h : ℝ) := by positivity
  have scaled : (1+(offset : ℝ)/(h : ℝ))^k ≤ Real.exp offset := by
    have point : 1+(offset : ℝ)/(h : ℝ) ≤ Real.exp ((offset : ℝ)/(h : ℝ)) :=
      by simpa [add_comm] using Real.add_one_le_exp ((offset : ℝ)/(h : ℝ))
    have step := pow_le_pow_left₀ (by positivity : 0≤1+(offset : ℝ)/(h : ℝ)) point k
    rw [←Real.exp_nat_mul] at step
    refine step.trans (Real.exp_le_exp.mpr ?_)
    calc
      (k : ℝ)*((offset : ℝ)/(h : ℝ)) ≤ (h : ℝ)*((offset : ℝ)/(h : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast kh) off
      _ = _ := by field_simp
  have power : ((A : ℝ)*((h : ℝ)+offset))^k ≤ ((2*(A : ℝ))^k*L^k)*Real.exp offset := by
    have mulEq : (A : ℝ)*((h : ℝ)+offset)=(A*(h : ℝ))*(1+(offset : ℝ)/(h : ℝ)) := by field_simp <;> ring
    have hA' : (A : ℝ)*(h : ℝ) ≤ (2*A)*L := by
      calc _ ≤ (A : ℝ)*(2*L) := mul_le_mul_of_nonneg_left limitLog (by positivity)
           _ = _ := by ring
    rw [mulEq,mul_pow]
    calc
      _ ≤ ((2*(A : ℝ))*L)^k*Real.exp offset :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hA' _) scaled (by positivity) (by positivity)
      _ = _ := by rw [mul_pow]
  constructor
  · have upper := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left power (show (0:ℝ)≤2 by positivity))
      (show 0≤(k.factorial : ℝ) by positivity)
    calc
      _ ≤ (rounded (A*(h+offset)) k : ℝ)+1 := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := ratio k le_rfl
      _ ≤ _ := upper
      _ = _ := by ring
  · intro j hj
    have small : 2^(h-1)<s := Nat.pow_pred_clog_lt_self (by decide) (by omega)
    have pred : h=h-1+1 := by omega
    have lessS : 2^h ≤ s^2 := by
      calc
        2^h=2^(h-1)*2 := by rw [←pow_succ,←pred]
        _ ≤ s*2 := Nat.mul_le_mul_right _ (by omega)
        _ ≤ s^2 := by rw [pow_two];exact Nat.mul_le_mul_left _ twoS
    have e : Real.exp 1≤(2:ℝ)^2 := by linarith [Real.exp_one_lt_d9]
    have expH : Real.exp ((A : ℝ)*(h : ℝ))≤ (s : ℝ)^(4*A) := by
      have cast : (A : ℝ)*(h : ℝ)=((A*h : ℕ) : ℝ)*1 := by push_cast;ring
      rw [cast,Real.exp_nat_mul]
      calc
        _ ≤ ((2:ℝ)^2)^(A*h) := pow_le_pow_left₀ (Real.exp_nonneg _) e _
        _ = ((2:ℝ)^h)^(2*A) := by rw [←pow_mul,←pow_mul];congr 1;ring
        _ ≤ ((s:ℝ)^2)^(2*A) := pow_le_pow_left₀ (by positivity) (by exact_mod_cast lessS) _
        _ = _ := by rw [←pow_mul];congr 1;omega
    have expOffset : Real.exp ((A : ℝ)*(offset : ℝ))≤(4:ℝ)^(A*offset) := by
      have cast : (A : ℝ)*(offset : ℝ)=((A*offset : ℕ) : ℝ)*1 := by push_cast;ring
      rw [cast,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_d9]) _
    have exponent : Real.exp ((A : ℝ)*((h : ℝ)+offset)) ≤ (4:ℝ)^(A*offset)*(s : ℝ)^(4*A) := by
      rw [mul_add,Real.exp_add,mul_comm (Real.exp ((A : ℝ)*(h : ℝ)))]
      exact mul_le_mul expOffset expH (by positivity) (by positivity)
    have hE := Real.pow_div_factorial_le_exp ((A : ℝ)*((h : ℝ)+offset)) (by positivity) j
    have bound : (rounded (A*(h+offset)) j : ℝ)+1 ≤ 2*(4:ℝ)^(A*offset)*(s : ℝ)^(4*A) := by
      apply (ratio j hj).trans
      rw [mul_div_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hE.trans exponent) (by positivity)
    exact_mod_cast bound
