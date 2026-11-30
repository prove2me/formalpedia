-- Prove2me | solution 1 for GRH.nonprincipal_damped_prime_mass_tracks_corrected_ramp
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:53:16.506408+00:00
-- url     : https://prove2.me/submissions/83666eb9-0de7-4211-b8bd-c68c41fd9ddd

import Theorems.hex_ad.hex_d0.Thm_GRH_nonprincipal_abel_mangoldt_slope_linear_error
import Theorems.hex_92.hex_2c.Thm_GRH_prime_only_corrected_ramp_sqrt_error
import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

private noncomputable abbrev kernel (k n : ℕ) : ℝ := max ((k:ℝ)/n-1) 0
private noncomputable abbrev full (b : ℕ → ℝ) (k : ℕ) :=
  ∑ n ∈ range (k+1), vonMangoldt n * b n * kernel k n
private noncomputable abbrev primes (b : ℕ → ℝ) (k : ℕ) :=
  ∑ n ∈ range (k+1) with n.Prime, vonMangoldt n * b n * kernel k n
private noncomputable abbrev nonprime (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  (if n.Prime then 0 else vonMangoldt n) * b n / n
private noncomputable abbrev prime (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  (if n.Prime then vonMangoldt n else 0) * b n / n
private noncomputable abbrev weight (b : ℕ → ℝ) (n : ℕ) : ℝ := vonMangoldt n * b n / n

private lemma tilt_range {n : ℕ} {u : ℝ} (hu : 0 < u) :
    0 ≤ (n:ℝ)^(-u) ∧ (n:ℝ)^(-u) ≤ 1 := by
  refine ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_⟩
  by_cases hn : n=0
  · simp [hn, Real.zero_rpow (neg_ne_zero.mpr hu.ne')]
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (by linarith)

private lemma finite_change (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1) (k : ℕ) (hk : 1 ≤ k)
    (u : ℝ) (hu : 0 < u) :
    |full b k - full (fun n => b n*(n:ℝ)^(-u)) k| ≤ 4*((k:ℝ)+1)*k*u := by
  rw [full,full,← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ range (k+1), |vonMangoldt n*b n*kernel k n -
          vonMangoldt n*(b n*(n:ℝ)^(-u))*kernel k n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ range (k+1), 4*(k:ℝ)*u := by
      apply sum_le_sum
      intro n hn
      by_cases hz : n=0
      · simp [hz]; positivity
      have hn0 : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      have hnk : (n:ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hn)
      have hlog := Real.log_nonneg hn1
      have ht := tilt_range (n:=n) hu
      have he : 1 - (n:ℝ)^(-u) ≤ u*Real.log n := by
        rw [Real.rpow_def_of_pos hn0]
        linarith [Real.add_one_le_exp (Real.log n * -u)]
      have hs := Real.log_le_rpow_div (x := (n:ℝ)) hn0.le (by norm_num : (0:ℝ)<1/2)
      rw [←Real.sqrt_eq_rpow] at hs
      have hs' : (Real.log n)^2 ≤ 4*(n:ℝ) := by
        have h := pow_le_pow_left₀ hlog (show Real.log n ≤ 2*Real.sqrt n by linarith) 2
        nlinarith [Real.sq_sqrt hn0.le]
      have hker : kernel k n ≤ (k:ℝ)/n := max_le (by linarith) (by positivity)
      rw [show vonMangoldt n*b n*kernel k n-vonMangoldt n*(b n*(n:ℝ)^(-u))*kernel k n =
            (vonMangoldt n* b n)*(1-(n:ℝ)^(-u))*kernel k n by ring,
          abs_mul,abs_mul,abs_mul,abs_of_nonneg (vonMangoldt_nonneg (n:=n)),
          abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg (show 0 ≤ kernel k n from le_max_right _ _)]
      calc
        _ ≤ (Real.log n)*(u*Real.log n)*((k:ℝ)/n) := by
          apply mul_le_mul _ hker (le_max_right _ _) (by positivity)
          exact mul_le_mul ((mul_le_mul_of_nonneg_left (hb n) vonMangoldt_nonneg).trans
            (by simpa using (vonMangoldt_le_log (n:=n)) : vonMangoldt n*1 ≤ Real.log n)) he
            (by linarith [ht.2]) hlog
        _ = (Real.log n)^2/n * ((k:ℝ)*u) := by ring
        _ ≤ 4*(k:ℝ)*u := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hn0).mpr hs') (by positivity)
    _ = _ := by simp [nsmul_eq_mul]; ring

private lemma clipped (b : ℕ → ℝ) (k : ℕ) (hs : Summable (weight b))
    (hc : Summable (nonprime b)) :
    Summable (fun n : ℕ => prime b n*(min n k : ℕ)) ∧
    primes b k + (k:ℝ)*(-(∑' n : ℕ, weight b n) + ∑' n : ℕ, nonprime b n) =
      -(∑' n : ℕ, prime b n*(min n k : ℕ)) := by
  have part (n : ℕ) : weight b n - nonprime b n = prime b n := by
    by_cases hn : n.Prime <;> simp [weight,nonprime,prime,hn]
  have hp : Summable (prime b) := (hs.sub hc).congr part
  have split : (∑' n : ℕ, weight b n) - (∑' n : ℕ, nonprime b n) = ∑' n : ℕ, prime b n := by
    rw [←hs.tsum_sub hc]; exact tsum_congr part
  let f (n : ℕ) : ℝ := if n.Prime then vonMangoldt n*b n*kernel k n else 0
  have zero (n : ℕ) (hn : n ∉ range (k+1)) : f n = 0 := by
    have hn' : k < n := by simpa using hn
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hle : (k:ℝ)/n ≤ 1 := (div_le_one hn0).mpr (by exact_mod_cast hn'.le)
    simp [f,kernel,max_eq_right (sub_nonpos.mpr hle)]
  have hf : HasSum f (primes b k) := by
    rw [primes,sum_filter]; exact hasSum_sum_of_ne_finset_zero zero
  have each (n : ℕ) : (k:ℝ)*prime b n - f n = prime b n*(min n k : ℕ) := by
    by_cases hprime : n.Prime
    · have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hprime.pos
      by_cases hn : n ≤ k
      · have hle : 1 ≤ (k:ℝ)/n := (one_le_div hn0).mpr (by exact_mod_cast hn)
        simp only [prime,f,kernel,hprime,if_true,min_eq_left hn,max_eq_left (sub_nonneg.mpr hle)]
        field_simp; ring
      · have hle : (k:ℝ)/n ≤ 1 := (div_le_one hn0).mpr (by exact_mod_cast (Nat.le_of_not_ge hn))
        simp [prime,f,kernel,hprime,min_eq_right (Nat.le_of_not_ge hn),max_eq_right (sub_nonpos.mpr hle),mul_comm]
    · simp [prime,f,hprime]
  have hclip : HasSum (fun n : ℕ => prime b n*(min n k : ℕ))
      ((k:ℝ)*(∑' n : ℕ, prime b n) - primes b k) := by
    rw [←funext each]
    exact (hp.hasSum.mul_left (k:ℝ)).sub hf
  refine ⟨hclip.summable, ?_⟩
  rw [hclip.tsum_eq,←split]; ring

theorem solution (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
      let u := ((k:ℝ)^2)⁻¹
      let w := fun n : ℕ => (if n.Prime then Real.log n else 0) * (χ (n:ZMod q)).re *
        (n:ℝ)^(-u) / n * (min n k : ℕ)
      let P := (∑ n ∈ range (k+1) with n.Prime, Real.log n * (χ (n:ZMod q)).re *
        max ((k:ℝ)/n-1) 0) + (k:ℝ)*((deriv χ.LFunction 1 / χ.LFunction 1).re +
        ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n) * (χ (n:ZMod q)).re/n)
      Summable w ∧ |P + ∑' n : ℕ, w n| ≤ C*Real.sqrt k := by
  obtain ⟨A,ε,hA,hε,hcal⟩ := GRH.nonprincipal_abel_mangoldt_slope_linear_error q χ hχ
  obtain ⟨E,hE,hcmp⟩ := GRH.prime_only_corrected_ramp_sqrt_error
  let b (n : ℕ) : ℝ := (χ (n:ZMod q)).re
  let c := (deriv χ.LFunction 1 / χ.LFunction 1).re
  have hb (n : ℕ) : |b n| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  have hlim : Tendsto (fun k : ℕ => ((k:ℝ)^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  refine ⟨2*E + 8 + A,by positivity,?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds hε),eventually_ge_atTop 1] with k hkε hk
  let u := ((k:ℝ)^2)⁻¹
  have hk1 : 1≤(k:ℝ) := by exact_mod_cast hk
  have hk0 : 0<(k:ℝ) := by linarith
  have hu : 0<u := by dsimp [u];positivity
  let v (n : ℕ) := b n*(n:ℝ)^(-u)
  have hv (n : ℕ) : |v n| ≤ 1 := by
    change |b n * (n:ℝ)^(-u)| ≤ 1
    rw [abs_mul,abs_of_nonneg (tilt_range (n:=n) hu).1]
    simpa using mul_le_mul (hb n) (tilt_range (n:=n) hu).2 (tilt_range (n:=n) hu).1 zero_le_one
  obtain ⟨hs,hd⟩ := hcal u hu hkε
  have heq (n : ℕ) : vonMangoldt n*(χ (n:ZMod q)).re*(n:ℝ)^(-u)/n = weight v n := by dsimp [weight,v,b];ring
  have hsv : Summable (weight v) := hs.congr heq
  rw [tsum_congr heq] at hd
  change |(∑' n : ℕ, weight v n)+c| ≤ A*u at hd
  have h1 := (hcmp b hb).2 k hk c
  have h2 := (hcmp v hv).2 k hk (-(∑' n : ℕ, weight v n))
  change |(full b k + k*c) - (primes b k + k*(c + ∑' n : ℕ, nonprime b n))| ≤ E*Real.sqrt k at h1
  change |(full v k + k*(-(∑' n : ℕ, weight v n))) -
    (primes v k + k*(-(∑' n : ℕ, weight v n) + ∑' n : ℕ, nonprime v n))| ≤ E*Real.sqrt k at h2
  obtain ⟨hc,hm⟩ := clipped v k hsv (hcmp v hv).1
  rw [hm] at h2
  have finite := finite_change b hb k hk u hu
  change |full b k - full v k| ≤ 4*((k:ℝ)+1)*k*u at finite
  have small : 4*((k:ℝ)+1)*k*u ≤ 8 := by dsimp [u]; field_simp; nlinarith
  have ku : (k:ℝ)*u ≤ 1 := by dsimp [u];field_simp;nlinarith
  have scale : |(k:ℝ)*((∑' n : ℕ, weight v n)+c)| ≤ A := by
    rw [abs_mul,abs_of_nonneg hk0.le]
    calc _ ≤ (k:ℝ)*(A*u) := mul_le_mul_of_nonneg_left hd hk0.le
         _ = A*((k:ℝ)*u) := by ring
         _ ≤ A := mul_le_of_le_one_right hA ku
  have sqrt1 : 1 ≤ Real.sqrt k := by simpa using (Real.sqrt_le_sqrt hk1)
  have hcost : 8 + A ≤ (8+A)*Real.sqrt k := le_mul_of_one_le_right (by positivity) sqrt1
  have w_eq (n : ℕ) : (if n.Prime then Real.log n else 0) * (χ (n:ZMod q)).re *
      (n:ℝ)^(-u)/n*(min n k : ℕ) = prime v n*(min n k : ℕ) := by
    by_cases h : n.Prime <;> simp [prime,v,b,h,vonMangoldt_apply_prime, mul_assoc]
  have p_eq : (∑ n ∈ range (k+1) with n.Prime, Real.log n * (χ (n:ZMod q)).re *
      kernel k n) = primes b k := by
    apply sum_congr rfl; intro n hn
    rw [vonMangoldt_apply_prime (mem_filter.mp hn).2]
  dsimp only
  refine ⟨hc.congr fun n => (w_eq n).symm, ?_⟩
  rw [tsum_congr w_eq,p_eq]
  change |primes b k + (k:ℝ)*(c + ∑' n : ℕ, nonprime b n) +
      (∑' n : ℕ, prime v n*(min n k : ℕ))| ≤ (2*E+8+A)*Real.sqrt k
  have fa := abs_le.mp (finite.trans small)
  have sa := abs_le.mp scale
  have h1a := abs_le.mp h1
  have h2a := abs_le.mp h2
  apply abs_le.mpr
  constructor <;> linarith only [fa.1,fa.2,sa.1,sa.2,h1a.1,h1a.2,h2a.1,h2a.2,hcost]
