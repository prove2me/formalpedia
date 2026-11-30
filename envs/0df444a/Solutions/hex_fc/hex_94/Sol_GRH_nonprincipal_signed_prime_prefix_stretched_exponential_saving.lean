-- Prove2me | solution 1 for GRH.nonprincipal_signed_prime_prefix_stretched_exponential_saving
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T04:11:04.386418+00:00
-- url     : https://prove2.me/submissions/db9b2648-f5ac-4a03-ac38-aba613ff82b0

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

-- Reuse the residue-class splitting and square-root prime-power removal
-- from GRH.nonprincipal_prime_prefix_three_log_saving. Keep the original
-- Siegel–Walfisz factor instead of replacing it by a logarithmic bound.
set_option maxHeartbeats 650000 in
theorem solution (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ a D : ℝ, 0 < a ∧ 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      |∑ i ∈ range (n+1), (if i.Prime then Real.log i else 0)*(χ (i:ZMod q)).re| ≤
        D*(n:ℝ)*Real.exp (-a*Real.sqrt (Real.log n)) := by
  obtain ⟨c,C,hc,hC,hSW⟩ := SWPort.Davenport.siegel_walfisz_ap 1 (by norm_num)
  obtain ⟨V,hV,hpow⟩ := square_error
  let b (i : ℕ) := (χ (i:ZMod q)).re
  have hb (x : ZMod q) : |(χ x).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  refine ⟨c,2*(q:ℝ)*C+V,hc,by positivity,?_⟩
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max (q:ℝ) ((2*c)^2))
  filter_upwards [hlog,eventually_ge_atTop 1] with n hl hn
  let m := n+1
  have hmn : 2 ≤ m := by dsimp [m];omega
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast Nat.le_succ n
  have logmon := Real.log_le_log hn0 hnm
  have hlog : max (q:ℝ) 1 ≤ Real.log m := by
    apply max_le
    · exact (le_max_left ..).trans (hl.trans logmon)
    · have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
      exact hq.trans ((le_max_left ..).trans (hl.trans logmon))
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

  let e := Real.exp (-c*Real.sqrt (Real.log n))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have de : Real.exp (-c*Real.sqrt (Real.log m)) ≤ e := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt logmon) (by linarith)
  have hmle : (m:ℝ) ≤ 2*(n:ℝ) := by dsimp [m];push_cast;linarith
  have main : (q:ℝ)*δ ≤ 2*(q:ℝ)*C*n*e := by
    dsimp only [δ];calc
      _ ≤ (q:ℝ)*(C*(2*(n:ℝ))*e) := mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hmle hC.le) de (Real.exp_pos _).le (by positivity)) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hln : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hroot : 2*c ≤ Real.sqrt (Real.log n) :=
    (Real.le_sqrt (by positivity) hln).mpr ((le_max_right ..).trans hl)
  have sq : Real.sqrt (n:ℝ) ≤ (n:ℝ)*e := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hn0]
    change Real.exp _ ≤ (n:ℝ)*Real.exp _
    rw [←Real.exp_log hn0] at ⊢
    simp only [Real.log_exp]
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [Real.sq_sqrt hln,mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg (Real.log n))]
  change |ordinary b n| ≤ (2*(q:ℝ)*C+V)*n*e
  linarith only [hab, main,mul_le_mul_of_nonneg_left sq hV]
