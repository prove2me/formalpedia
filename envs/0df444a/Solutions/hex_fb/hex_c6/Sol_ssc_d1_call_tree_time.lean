-- Prove2me | solution 1 for ssc_d1_call_tree_time
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:27.400753+00:00
-- url     : https://prove2.me/submissions/0faba332-4d23-4f00-8b60-69731a0c35e0

import Theorems.hex_3f.hex_75.Thm_ssc_d1_tree_size
import Theorems.hex_29.hex_db.Thm_ssc_d1_cost_absorption
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Complex.ExponentialBounds


theorem solution (s inputSize degree depth : ℕ) (hs : 2≤s) (A B C D : ℝ)
    (hB : 0≤B) (hC : 0≤C) (hD : 0≤D)
    (width : ℕ→ℕ) (root : width 0=1)
    (dCap : (depth:ℝ)≤D*Real.logb 2 s)
    (branch : ∀ d, (width (d+1):ℝ)≤width d*((2:ℝ)^(B*Real.logb 2 s))*
      Real.exp ((C*Ssc.cspExponent s)*(Real.sqrt 2/8)^d))
    (time : ℕ) (cost : (time:ℝ)≤((Finset.range (depth+1)).sum width:ℕ)*(inputSize:ℝ)^degree*
      (2:ℝ)^(A*Ssc.cspExponent s)) :
    (time:ℝ)≤(inputSize:ℝ)^degree * (2:ℝ)^((A+4*C+1000*(B+1)*D)*Ssc.cspExponent s) := by
  let L := Real.logb 2 s
  let E := Ssc.cspExponent s
  let q := Real.sqrt 2/8
  have hL : 1≤L := by
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hs)
  have hE : 0≤E := by dsimp [E,Ssc.cspExponent]; positivity
  have qpos : 0≤q := by dsimp [q]; positivity
  have qmax : q≤1/2 := by
    dsimp [q]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have geom := ssc_d1_tree_size ((2:ℝ)^(B*L)) (C*E) q
    (Real.one_le_rpow (by norm_num) (mul_nonneg hB (by linarith))) (mul_nonneg hC hE) qpos
    (by linarith) width root branch depth
  have expBound : Real.exp (C*E/(1-q))≤(2:ℝ)^(4*(C*E)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    have ratio : (C*E)/(1-q)≤2*(C*E) := by
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith [mul_nonneg (mul_nonneg hC hE) (show 0≤1/2-q by linarith)]
    have half : 0≤Real.log 2-1/2 := by linarith [Real.log_two_gt_d9]
    exact ratio.trans (by nlinarith [mul_nonneg (mul_nonneg hC hE) half])
  have overhead : (1+B*L)*(depth:ℝ) ≤ 1000*(B+1)*D*E := by
    calc
      _ ≤ ((B+1)*L)*(D*L) := mul_le_mul (by linarith) dCap (by positivity) (by positivity)
      _ = ((B+1)*D)*L^2 := by ring
      _ ≤ ((B+1)*D)*(1000*E) := mul_le_mul_of_nonneg_left (ssc_d1_cost_absorption s hs).2 (by positivity)
      _ = _ := by ring
  have dSmall : (depth:ℝ)+1≤(2:ℝ)^depth := by exact_mod_cast Nat.lt_two_pow_self (n:=depth)
  have levels : ((depth:ℝ)+1)*((2:ℝ)^(B*L))^depth≤(2:ℝ)^(1000*(B+1)*D*E) := by
    calc
      _ ≤ (2:ℝ)^depth*((2:ℝ)^(B*L))^depth := by gcongr
      _ = (2:ℝ)^((1+B*L)*(depth:ℝ)) := by
        rw [←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_mul (by norm_num),←Real.rpow_add (by norm_num)]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) overhead
  have count := geom.trans (mul_le_mul levels expBound (Real.exp_pos _).le (by positivity))
  calc
    (time:ℝ) ≤ _ := cost
    _ ≤ (2:ℝ)^(1000*(B+1)*D*E)*2^(4*(C*E))*(inputSize:ℝ)^degree*2^(A*E) := by gcongr
    _ = _ := by
      rw [show (2:ℝ)^(1000*(B+1)*D*E)*2^(4*(C*E))*(inputSize:ℝ)^degree*2^(A*E) =
        (inputSize:ℝ)^degree*(2^(1000*(B+1)*D*E)*2^(4*(C*E))*2^(A*E)) by ring,
        ←Real.rpow_add (by norm_num),←Real.rpow_add (by norm_num)]
      congr 2
      ring
