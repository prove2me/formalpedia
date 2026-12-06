-- Prove2me | solution 1 for ssc_ham_total_cost
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:47:17.896181+00:00
-- url     : https://prove2.me/submissions/b9fd6b7d-3e0f-43ec-824e-bae99c937449

import Definitions.hex_f6.hex_3c.Def_SscHamGrowth
import Theorems.hex_74.hex_21.Thm_ssc_ham_stream_preserves_tour
import Theorems.hex_af.hex_47.Thm_ssc_ham_local_exponent
import Theorems.hex_f4.hex_d4.Thm_ssc_csp_absorbs_polynomial

open Ssc Ssc.HamOriginal Ssc.HamWindow Ssc.CoverGrowth
set_option maxHeartbeats 1000000

private theorem globalHigh {n : ℕ} (E : Arcs (n+1)) (hn : 2≤n+1) (big : 4096≤H (n+1)) :
    high E*P (n+1)≤338*(n+1) := by
  let v := n+1
  have pos : 0<P v := by have := four hn big;change 4≤P v at this;omega
  apply (Nat.le_div_iff_mul_le pos).1
  apply Finset.sup_le
  intro C hC
  apply (Nat.le_div_iff_mul_le pos).2
  have listed : C∈parts E := List.mem_toFinset.mp hC
  have small := (ssc_ham_stream_preserves_tour (HamExternal.src v) (HamExternal.dst v) (HamExternal.labels E)).2.1 C listed
  have size : (restricted E C).card≤(C∩HamExternal.labels E).card := Finset.card_image_le
  exact heavyBits (restricted E C) hn big (size.trans (small.le.trans (arcs hn big)))

private theorem globalPrice {n : ℕ} (E : Arcs (n+1)) (c : ℕ) (hn : 2≤n+1) (big : 4096≤H (n+1)) :
    price E c≤2^⌈(c:ℝ)*(2048*hamExponent (n+1))⌉₊ := by
  unfold price
  apply max_le (Nat.two_pow_pos _)
  apply Finset.sup_le
  intro C _
  apply Finset.sup_le
  intro j _
  apply Finset.sup_le
  intro t _
  unfold fee contextKey
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg c)
  exact ssc_ham_local_exponent (restricted E C) _ _ hn big

attribute [local irreducible] price parts high TourSearch.quotaBits
theorem solution {n : ℕ} (E : Arcs (n+1)) (c p : ℕ) (hn : 2≤n+1) (big : 4096≤H (n+1)) :
    ((((encodeDigraph E).length+2:ℕ):ℝ)^p)*(totalCost E c:ℝ)≤
      (2:ℝ)^(((400+2048*c+64*p:ℕ):ℝ)*hamExponent (n+1)) := by
  let v := n+1
  let e := width v
  let a := high E
  let b := TourSearch.quotaBits v
  let F := hamExponent v
  let R := ⌈(c:ℝ)*(2048*F)⌉₊
  let U := 16*e+a+b+R
  let g := (HamStream.d v (v*v))^(HamStream.ell v)
  have branch : g≤2^(6*e) := population hn big
  have bits := oracleBits v
  have head : g^2*2^HamStream.costBits v (v*v) (HamStream.ell v)≤2^U := calc
    _ ≤ (2^(6*e))^2*2^(4*e) := Nat.mul_le_mul (Nat.pow_le_pow_left branch 2) (Nat.pow_le_pow_right (by decide) bits)
    _ = 2^(16*e) := by rw [←pow_mul,←pow_add];congr 1;omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp only [U];omega)
  have tail : g*(2^a*(2^b*price E c))≤2^U := calc
    _ ≤ 2^(6*e)*(2^a*(2^b*2^R)) := Nat.mul_le_mul branch (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (globalPrice E c hn big)))
    _ = 2^(6*e+(a+(b+R))) := by simp only [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp only [U];omega)
  have price_ : totalCost E c≤2^(U+1) := (Nat.add_le_add head tail).trans_eq (by rw [pow_succ];omega)
  have wcharge : e*P v≤1*v := by simpa only [e,width,pow_two,mul_assoc,one_mul] using (product hn big).1
  have e1 : (e:ℝ)≤F := by simpa only [Nat.cast_one,one_mul] using HamGrowth.pay hn big wcharge
  have a1 : (a:ℝ)≤338*F := by exact_mod_cast HamGrowth.pay hn big (globalHigh E hn big)
  have paddedBig := big.trans (HamGrowth.monoH (by omega : 0<v) (padded hn).1)
  have b1 : (b:ℝ)≤4*F := by exact_mod_cast HamGrowth.pay hn big (quota hn paddedBig)
  obtain ⟨csp,f1⟩ := HamGrowth.compare hn big
  change 1≤F at f1
  have Rcap : (R:ℝ)≤(c:ℝ)*(2048*F)+1 := (Nat.ceil_lt_add_one (by positivity : 0≤(c:ℝ)*(2048*F))).le
  have costExp : ((U+1:ℕ):ℝ)≤(400+2048*(c:ℝ))*F := by
    dsimp only [U];push_cast;linarith
  have budget : (totalCost E c:ℝ)≤(2:ℝ)^((400+2048*(c:ℝ))*F) := calc
    _ ≤ (2:ℝ)^(U+1) := by exact_mod_cast price_
    _ = (2:ℝ)^(((U+1:ℕ):ℝ)) := (Real.rpow_natCast ..).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) costExp
  have len : (encodeDigraph E).length+2≤(v+2)^2 := by rw [(dimensions E).1];dsimp only [v];nlinarith
  have poly : ((((encodeDigraph E).length+2:ℕ):ℝ)^p)≤(2:ℝ)^((64*(p:ℝ))*F) := calc
    _ ≤ (((v+2:ℕ):ℝ)^2)^p := by exact_mod_cast Nat.pow_le_pow_left len p
    _ = ((v+2:ℕ):ℝ)^(2*p) := (pow_mul ..).symm
    _ ≤ _ := (ssc_csp_absorbs_polynomial v (2*p) hn).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      push_cast;change cspExponent v≤F at csp;nlinarith only [mul_le_mul_of_nonneg_left csp (Nat.cast_nonneg p)]))
  calc
    _ ≤ (2:ℝ)^((64*(p:ℝ))*F)*(2:ℝ)^((400+2048*(c:ℝ))*F) := mul_le_mul poly budget (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [←Real.rpow_add (by norm_num)];congr 1;push_cast;ring
