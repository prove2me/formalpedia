-- Prove2me | solution 1 for GRH.nonprincipal_prime_prefix_three_log_saving
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T03:10:48.199252+00:00
-- url     : https://prove2.me/submissions/321b857d-e946-4e19-98c8-32807ca65ba9

import Theorems.hex_49.hex_f1.Thm_SWPort_Davenport_siegel_walfisz_ap
import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

private noncomputable abbrev ordinary (b : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), (if i.Prime then Real.log i else 0)*b i
private noncomputable abbrev mangoldt (b : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), vonMangoldt i*b i

private lemma split_classes (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (n : ℕ) :
    mangoldt (fun i => (χ (i:ZMod q)).re) n =
      ∑ a : ZMod q, (χ a).re*(SWPort.Davenport.psiAP (n+1) q a.val - ((n+1:ℕ):ℝ)/q.totient) := by
  classical
  have hz : ∑ a : ZMod q, (χ a).re = 0 := by
    simpa only [Complex.re_sum,Complex.zero_re] using congrArg Complex.re (MulChar.sum_eq_zero_of_ne_one hχ)
  simp_rw [mul_sub]
  rw [sum_sub_distrib,←sum_mul,hz,zero_mul,sub_zero]
  simp only [SWPort.Davenport.psiAP,ZMod.natCast_zmod_val,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro i hi
  simp [mul_comm]

private lemma square_error :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (b : ℕ → ℝ), (∀ i, |b i| ≤ 1) → ∀ n,
    |ordinary b n - mangoldt b n| ≤ V*Real.sqrt n := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro b hb n
  have hw : (∑ i ∈ range (n+1), if i.Prime then 0 else vonMangoldt i) =
      Chebyshev.psi n - Chebyshev.theta n := by
    have ht : Icc 0 n = range (n+1) := by ext i; simp
    rw [Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast,ht,sum_filter,←sum_sub_distrib]
    apply sum_congr rfl; intro i hi
    by_cases hp : i.Prime
    · simp [hp,vonMangoldt_apply_prime hp]
    · simp [hp]
  rw [ordinary,mangoldt,←sum_sub_distrib]
  calc _ ≤ ∑ i ∈ range (n+1), |(if i.Prime then Real.log i else 0)*b i - vonMangoldt i*b i| :=
           abs_sum_le_sum_abs _ _
       _ ≤ ∑ i ∈ range (n+1), if i.Prime then 0 else vonMangoldt i := by
           apply sum_le_sum; intro i hi
           by_cases hp : i.Prime
           · simp [hp,vonMangoldt_apply_prime hp]
           · simp only [hp,if_false,zero_mul,zero_sub,abs_neg,abs_mul,abs_of_nonneg (vonMangoldt_nonneg (n:=i))]
             exact mul_le_of_le_one_right vonMangoldt_nonneg (hb i)
       _ = _ := hw
       _ ≤ C*Real.sqrt n := hC n
       _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)

private lemma log_decay (c x : ℝ) (hc : 0<c) (hx : 1 ≤ x) :
    Real.exp (-c*Real.sqrt x)*(1+x)^3 ≤ 5760/c^6 := by
  have hs := Real.sq_sqrt (by linarith : 0≤x)
  have he := Real.pow_div_factorial_le_exp (c*Real.sqrt x) (mul_nonneg hc.le (Real.sqrt_nonneg _)) 6
  norm_num [mul_pow] at he
  have h6 : Real.sqrt x ^6 = x^3 := by rw [show (6:ℕ)=2*3 by decide,pow_mul,hs]
  rw [h6] at he
  have hp : (1+x)^3 ≤ (2*x)^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  rw [neg_mul,Real.exp_neg,inv_mul_eq_div]
  apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hc 6)).mpr
  calc (1+x)^3*c^6 ≤ (2*x)^3*c^6 := mul_le_mul_of_nonneg_right hp (by positivity)
       _ ≤ _ := by linarith only [he]

private lemma sqrt_logs (x : ℝ) (hx : 1≤x) :
    Real.sqrt x*(1+Real.log x)^3 ≤ 343*x := by
  have hx0 : 0<x := by linarith
  have h := Real.log_le_rpow_div hx0.le (by norm_num : (0:ℝ)<1/6)
  have h1 := Real.one_le_rpow hx (by norm_num : 0≤(1/6:ℝ))
  have hc : (1+Real.log x)^3 ≤ (7*x^(1/6:ℝ))^3 :=
    pow_le_pow_left₀ (by linarith [Real.log_nonneg hx]) (by linarith) 3
  have hpow : (x^(1/6:ℝ))^3 = Real.sqrt x := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hx0.le,Real.sqrt_eq_rpow]
    norm_num
  calc _ ≤ Real.sqrt x*(7*x^(1/6:ℝ))^3 := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)
       _ = _ := by rw [mul_pow,hpow];nlinarith [Real.sq_sqrt hx0.le]

set_option maxHeartbeats 900000 in
theorem solution (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n →
      |∑ i ∈ range (n+1), (if i.Prime then Real.log i else 0)*(χ (i:ZMod q)).re| *
          (1+Real.log n)^3 ≤ D*(n:ℝ) := by
  obtain ⟨c,C,hc,hC,hSW⟩ := SWPort.Davenport.siegel_walfisz_ap 1 (by norm_num)
  obtain ⟨V,hV,hpow⟩ := square_error
  let b (i : ℕ) := (χ (i:ZMod q)).re
  have hb (x : ZMod q) : |(χ x).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  let G := (q:ℝ)*C*(5760/c^6)
  let L := 2*G + 343*V
  have hG : 0≤G := by dsimp [G]; positivity
  have hL : 0≤L := by dsimp [L]; positivity
  have hnlim : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hlog := (Real.tendsto_log_atTop.comp hnlim).eventually_ge_atTop (max (q:ℝ) 1)
  have eventual : ∀ᶠ n : ℕ in atTop, |ordinary b n| * (1+Real.log n)^3 ≤ L*n := by
    filter_upwards [hlog,eventually_ge_atTop 1] with n hlog hn
    let m := n+1
    have hmn : 2≤ m := by dsimp [m]; omega
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
    have hm1 : (1:ℝ)≤ m := by exact_mod_cast (show 1≤ m by omega)
    change max (q:ℝ) 1 ≤ Real.log m at hlog
    have hmq : (q:ℝ) ≤ (Real.log m)^(1:ℝ) := by rw [Real.rpow_one];exact (le_max_left ..).trans hlog
    let δ := C*(m:ℝ)*Real.exp (-c*Real.sqrt (Real.log m))
    have hd : 0 ≤ δ := by dsimp [δ]; positivity
    have each (a : ZMod q) : |(χ a).re*(SWPort.Davenport.psiAP m q a.val - (m:ℝ)/q.totient)| ≤ δ := by
      by_cases ha : IsUnit a
      · have ac : Nat.Coprime a.val q := (ZMod.isUnit_iff_coprime a.val q).mp (by simpa using ha)
        have sw := hSW m q a.val hmn (NeZero.pos q) hmq ac
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hb a)).trans sw
      · simpa [χ.map_nonunit ha] using hd
    have hm : |mangoldt b n| ≤ (q:ℝ)*δ := by
      rw [show mangoldt b n = _ from split_classes q χ hχ n]
      calc _ ≤ ∑ a : ZMod q, |(χ a).re*(SWPort.Davenport.psiAP m q a.val - (m:ℝ)/q.totient)| :=
             abs_sum_le_sum_abs _ _
           _ ≤ ∑ _a : ZMod q, δ := sum_le_sum fun a _ => each a
           _ = _ := by simp [nsmul_eq_mul]
    have herr := hpow b (fun i => hb _) n
    have hab : |ordinary b n| ≤ (q:ℝ)*δ + V*Real.sqrt n := by
      calc _ = |(ordinary b n-mangoldt b n)+mangoldt b n| := by rw [sub_add_cancel]
           _ ≤ _ := (abs_add_le ..).trans (by linarith only [hm,herr])
    have lnon : 0≤1+Real.log n := by linarith [Real.log_nonneg hn1]
    have hlogmon : (1+Real.log n)^3 ≤ (1+Real.log m)^3 := by
      apply pow_le_pow_left₀ lnon; linarith [Real.log_le_log (by linarith : (0:ℝ)<n) (by exact_mod_cast Nat.le_succ n : (n:ℝ) ≤ m)]
    have hmain : ((q:ℝ)*δ)*(1+Real.log n)^3 ≤ G*(m:ℝ) := by
      calc _ ≤ ((q:ℝ)*δ)*(1+Real.log m)^3 := mul_le_mul_of_nonneg_left hlogmon (by positivity)
           _ = ((q:ℝ)*C*m)*(Real.exp (-c*Real.sqrt (Real.log m))*(1+Real.log m)^3) := by dsimp [δ];ring
           _ ≤ ((q:ℝ)*C*m)*(5760/c^6) := mul_le_mul_of_nonneg_left
             (log_decay c (Real.log m) hc ((le_max_right ..).trans hlog)) (by positivity)
           _ = _ := by dsimp [G];ring
    have hs := mul_le_mul_of_nonneg_left (sqrt_logs n hn1) hV
    have hmle : (m:ℝ) ≤ 2*(n:ℝ) := by dsimp [m];push_cast; linarith
    have h := mul_le_mul_of_nonneg_right hab (pow_nonneg lnon 3)
    dsimp only [L]
    linarith only [h,hmain,hs,mul_le_mul_of_nonneg_left hmle hG]
  obtain ⟨N,hN⟩ := eventually_atTop.1 eventual
  let cost (n : ℕ) := |ordinary b n| * |1+Real.log n|^3
  let B := ∑ n ∈ range N, cost n
  have hb0 (i : ℕ) : 0≤cost i := by dsimp [cost];positivity
  have hB : 0≤B := sum_nonneg fun i _ => hb0 i
  refine ⟨L+B,add_nonneg hL hB,?_⟩
  intro n hn
  change |ordinary b n| * (1+Real.log n)^3 ≤ (L+B)*n
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  by_cases hl : N ≤ n
  · exact (hN n hl).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
  · have hsmall : cost n ≤ B := single_le_sum (fun i _ => hb0 i) (mem_range.mpr (Nat.lt_of_not_ge hl))
    dsimp [cost] at hsmall
    rw [abs_of_nonneg (show 0≤1+Real.log n by linarith [Real.log_nonneg hn1])] at hsmall
    exact hsmall.trans ((le_mul_of_one_le_right hB hn1).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)))
