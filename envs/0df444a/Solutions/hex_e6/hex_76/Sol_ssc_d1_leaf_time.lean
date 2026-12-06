-- Prove2me | solution 1 for ssc_d1_leaf_time
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:01.548352+00:00
-- url     : https://prove2.me/submissions/8ac79c05-4e4c-4559-80bc-54b7f0296e2e

import Definitions.hex_d8.hex_0b.Def_SscParameters
import Definitions.hex_69.hex_63.Def_SscTensor
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


theorem solution (s : ℕ) (hs : 2≤s) :
    (Ssc.D1.leafThreshold s (Nat.clog 2 s):ℝ) ≤ 1+2*Ssc.cspExponent s := by
  let logarithm := Real.logb 2 s
  let L := Nat.clog 2 s
  let k := L.sqrt
  have small : 1≤logarithm := by
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hs)
  have rounded : logarithm≤(L:ℝ) := by
    dsimp [logarithm,L]
    rw [←Real.natCeil_logb_natCast 2 s]
    simpa using (Nat.le_ceil (Real.logb 2 (s:ℝ)))
  have Lpos : 0<L := by exact_mod_cast (show (0:ℝ)<L by linarith)
  have kpos : 0<k := Nat.sqrt_pos.mpr Lpos
  have kr : (1:ℝ)≤k := by exact_mod_cast kpos
  have bound : (L:ℝ)≤((k:ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' L).le
  have rt : Real.sqrt logarithm ≤2*k :=
    (Real.sqrt_le_iff.mpr ⟨by positivity,rounded.trans bound⟩ : Real.sqrt logarithm≤(k:ℝ)+1).trans (by linarith)
  let H := Ssc.D1.leafThreshold s L
  have bits : H*k≤s+k := (Nat.div_mul_le_self (s+k-1) k).trans (by omega)
  have pos : (0:ℝ)<k := by linarith
  have hb : (H:ℝ)≤1+s/k := by
    have h : (H:ℝ)*k≤s+k := by exact_mod_cast bits
    rw [add_div' (s:ℝ) 1 k pos.ne']
    apply (le_div_iff₀ pos).mpr
    linarith
  have rootPos := Real.sqrt_pos.mpr (show 0<logarithm by linarith)
  have reciprocal : (s:ℝ)/k≤2*((s:ℝ)/Real.sqrt logarithm) := by
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ pos rootPos).mpr
    nlinarith [mul_le_mul_of_nonneg_left rt (by positivity : 0≤(s:ℝ))]
  exact hb.trans (by change 1+(s:ℝ)/k≤1+2*((s:ℝ)/Real.sqrt logarithm); linarith)
