-- Prove2me | solution 1 for GRH.maximal_prime_residue_energy_of_the_square_moebius_residual
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T15:01:47.187419+00:00
-- url     : https://prove2.me/submissions/473ebbfa-ccab-4d2c-879b-76353b76d153

import Definitions.hex_37.hex_5d.Def_GRH_MaximalMoebius
import Theorems.hex_19.hex_e8.Thm_GRH_dyadic_maximal_mean_square_from_translated_interval_bounds
import Theorems.hex_59.hex_14.Thm_GRH_large_sieve_for_prime_residue_deviations_on_translated_intervals
import Theorems.hex_c5.hex_b2.Thm_GRH_prime_square_fourier_filter_and_coprime_harmonic_recursion
import Theorems.hex_ad.hex_e3.Thm_Helfgott_coprime_mobius_reciprocal_le_one
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset GRH.OneSidedMoebius GRH.MaximalMoebius GRH.SquarefullFrequencies

local instance residualPrimeNonzero (p : Nat.Primes) : NeZero p.val := ⟨p.property.ne_zero⟩

/- The comparison between the two harmonic corrections uses the finite recursion as in
https://prove2.me/theorems/35ede6c1-bad7-4f7f-9285-88a906723886. -/
private theorem harmonicBound (q U : ℕ) [NeZero q] : |GRH.reducedMoebiusHarmonic q U| ≤ 1 := by
  have hi : Ioc 0 U = Icc 1 U := by ext k; simp; omega
  simpa only [GRH.reducedMoebiusHarmonic,hi,ZMod.isUnit_iff_coprime] using
    Helfgott.coprime_mobius_reciprocal_le_one q U

private theorem harmonicDiff (p : Nat.Primes) (U : ℕ) :
    |(GRH.reducedMoebiusHarmonic 1 U)^2-(primeHarmonic p U)^2| ≤ 2/(p.val : ℝ) := by
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  let x := GRH.reducedMoebiusHarmonic 1 U
  let y := primeHarmonic p U
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hr := (GRH.prime_square_fourier_filter_and_coprime_harmonic_recursion p.val p.property).2 U
  change y=x+_ at hr
  have hsub : |x-y| ≤ 1/(p.val : ℝ) := by
    rw [show x-y = -(GRH.reducedMoebiusHarmonic p.val (U/p.val)/(p.val : ℝ)) by linarith only [hr],
      abs_neg,abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (harmonicBound p.val _) hp.le
  have hx : |x| ≤ 1 := harmonicBound 1 U
  have hy : |y| ≤ 1 := harmonicBound p.val U
  have Hadd : |x+y| ≤ 2 :=
    (abs_add_le x y).trans (by linarith only [hx,hy])
  change |x^2-y^2| ≤ _
  rw [show x^2-y^2=(x-y)*(x+y) by ring,abs_mul]
  calc
    _ ≤ (1/(p.val : ℝ))*2 := mul_le_mul hsub Hadd (abs_nonneg _) (by positivity)
    _ = _ := by ring

private noncomputable def deviation (i : PrimeClass) (N : ℕ) : ℝ :=
  residue i.2 N-residue (0:ZMod 1) N/(i.1.val:ℝ)

private theorem prefixChange {q : ℕ} (a : ZMod q) (h L : ℕ) :
    residue a (h+L)-residue a h =
      ∑ k ∈ range L, if ((h+1+k:ℕ):ZMod q)=a then (ArithmeticFunction.moebius (h+1+k):ℝ) else 0 := by
  unfold residue
  rw [show h+L+1=(h+1)+L by omega,sum_range_add,add_sub_cancel_left]

private theorem deviationChange (i : PrimeClass) (h L : ℕ) :
    deviation i (h+L)-deviation i h =
      intervalDeviation i (h+1) L (fun n => (ArithmeticFunction.moebius (h+1+n):ℝ)) := by
  have one (n : ℕ) : (n:ZMod 1)=0 := Subsingleton.elim _ _
  calc
    _ = (residue i.2 (h+L)-residue i.2 h) -
          (residue (0:ZMod 1) (h+L)-residue (0:ZMod 1) h)/(i.1.val:ℝ) := by dsimp [deviation];ring
    _ = _ := by rw [prefixChange,prefixChange];simp only [one,if_true,intervalDeviation]

private theorem prefixEnergy (Q J : ℕ) (hQ : 0 < Q) (P : Finset Nat.Primes)
    (hp : ∀ p ∈ P, Q < p.val ∧ p.val ≤ 2*Q) (n : PrimeClass → ℕ)
    (hn : ∀ i ∈ classes P, n i ≤ 2^J) :
    (∑ i ∈ classes P, (i.1.val:ℝ)*(deviation i (n i))^2) ≤
      (2*((J:ℝ)+1)*Q*Real.sqrt ((2:ℝ)^J)+8*(2:ℝ)^J)^2 := by
  have e (h j : ℕ) : (∑ i ∈ classes P, (i.1.val:ℝ)*(deviation i (h+2^j)-deviation i h)^2) ≤
      ((2*(Q:ℝ))^2+13*(2:ℝ)^j)*(2:ℝ)^j := by
    let c := fun n : ℕ => (ArithmeticFunction.moebius (h+1+n):ℝ)
    have hsieve := GRH.large_sieve_for_prime_residue_deviations_on_translated_intervals Q (h+1) (2^j) hQ P hp c
    have hm (n : ℕ) : |c n| ≤ 1 := by
      dsimp only [c]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=h+1+n))
    have cap : (∑ k ∈ range (2^j), (c k)^2) ≤ (2:ℝ)^j := by
      calc
        _ ≤ ∑ _k ∈ range (2^j), (1:ℝ)^2 := sum_le_sum (fun k _ => by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (c k)) (hm k) 2)
        _ = _ := by simp
    simp_rw [deviationChange]
    change (∑ i ∈ classes P, (i.1.val:ℝ)*(intervalDeviation i (h+1) (2^j) c)^2) ≤ _
    rw [Nat.cast_pow,Nat.cast_ofNat] at hsieve
    rw [show (2*(Q:ℝ))^2=4*(Q:ℝ)^2 by ring]
    exact hsieve.trans (mul_le_mul_of_nonneg_left cap (by positivity))
  have h := GRH.dyadic_maximal_mean_square_from_translated_interval_bounds (classes P) (fun i => (i.1.val:ℝ))
    (fun i _ => Nat.cast_nonneg _) deviation (2*(Q:ℝ)) (by positivity) e J 0 n hn
  have dz (i : PrimeClass) : deviation i 0=0 := by simp [deviation,residue]
  simp only [Nat.zero_add,dz,sub_zero] at h
  convert h using 1
  ring

private theorem errorBound (i : PrimeClass) (v X : ℕ) (hv : v^2 ≤ X) :
    |relativeResidual i v-deviation i (v^2)| ≤ 2*(X:ℝ)/(i.1.val:ℝ)^2 := by
  let p := i.1
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have h := harmonicDiff p v
  rw [abs_sub_comm] at h
  have he : relativeResidual i v-deviation i (v^2) =
      (v:ℝ)^2*((primeHarmonic p v)^2-(GRH.reducedMoebiusHarmonic 1 v)^2)/p.val := by
    dsimp only [relativeResidual,primeResidual,squareResidual,deviation,primeHarmonic,p]
    push_cast
    ring
  rw [he,abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos hp]
  have hv' : (v:ℝ)^2 ≤ X := by exact_mod_cast hv
  calc
    _ ≤ ((X:ℝ)*(2/(p.val:ℝ)))/p.val :=
      div_le_div_of_nonneg_right (mul_le_mul hv' h (abs_nonneg _) (Nat.cast_nonneg _)) hp.le
    _ = _ := by dsimp [p];ring

private theorem allCutoffs (Q J : ℕ) (hQ : 0 < Q) (P : Finset Nat.Primes)
    (hp : ∀ p ∈ P, Q < p.val ∧ p.val ≤ 2*Q) (v : PrimeClass → ℕ)
    (hv : ∀ i ∈ classes P, (v i)^2 ≤ 2^J) :
    (∑ i ∈ classes P, (i.1.val:ℝ)*(relativeResidual i (v i))^2) ≤ energyBound Q J := by
  classical
  let X : ℝ := (2:ℝ)^J
  let w := fun i : PrimeClass => (i.1.val:ℝ)
  let f := fun i => deviation i ((v i)^2)
  let e := fun i => relativeResidual i (v i)-f i
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hX : 0 < X := by dsimp [X];positivity
  have raw := prefixEnergy Q J hQ P hp (fun i => (v i)^2) hv
  have hcard : P.card ≤ Q := by
    have h := card_le_card_of_injOn (s:=P) (t:=Ioc Q (2*Q)) (fun p => p.val)
      (fun p h => mem_Ioc.mpr (hp p h)) (fun _ _ _ _ eq => Subtype.ext eq)
    rw [Nat.card_Ioc] at h
    omega
  have err (i : PrimeClass) (hi : i ∈ classes P) : |e i| ≤ 2*X/(i.1.val:ℝ)^2 := by
    simpa only [e,f,X,Nat.cast_pow,Nat.cast_ofNat] using errorBound i (v i) (2^J) (hv i hi)
  have row (p : Nat.Primes) (hp' : p ∈ P) :
      (∑ a : ZMod p.val, w ⟨p,a⟩*(e ⟨p,a⟩)^2) ≤ (2*X/(Q:ℝ))^2 := by
    have hpp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
    have hqle : (Q:ℝ) ≤ p.val := by exact_mod_cast (hp p hp').1.le
    calc
      _ ≤ ∑ _a : ZMod p.val, (p.val:ℝ)*(2*X/(p.val:ℝ)^2)^2 := by
        apply sum_le_sum
        intro a _
        have ha : (⟨p,a⟩:PrimeClass) ∈ classes P := mem_sigma.mpr ⟨hp',mem_univ a⟩
        apply mul_le_mul_of_nonneg_left _ hpp.le
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (err ⟨p,a⟩ ha) 2
      _ = (2*X/(p.val:ℝ))^2 := by
        simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
        field_simp
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity) hQ' hqle) 2
  have herror : (∑ i ∈ classes P, w i*(e i)^2) ≤ 4*X^2/Q := by
    calc
      _ = ∑ p ∈ P, ∑ a : ZMod p.val, w ⟨p,a⟩*(e ⟨p,a⟩)^2 := by rw [classes,sum_sigma]
      _ ≤ ∑ _p ∈ P, (2*X/(Q:ℝ))^2 := sum_le_sum row
      _ = (P.card:ℝ)*(2*X/(Q:ℝ))^2 := by simp
      _ ≤ (Q:ℝ)*(2*X/(Q:ℝ))^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
      _ = _ := by field_simp;norm_num
  have compare (i : PrimeClass) : w i*(relativeResidual i (v i))^2 ≤
      2*(w i*(f i)^2)+2*(w i*(e i)^2) := by
    have he : relativeResidual i (v i)=f i+e i := by dsimp only [e];ring
    have hsq : (f i+e i)^2 ≤ 2*(f i)^2+2*(e i)^2 := by nlinarith only [sq_nonneg (f i-e i)]
    rw [he]
    calc
      _ ≤ w i*(2*(f i)^2+2*(e i)^2) := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
      _ = _ := by ring
  have total := sum_le_sum (s:=classes P) (fun i _ => compare i)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at total
  change (∑ i ∈ classes P, w i*(f i)^2) ≤ (2*((J:ℝ)+1)*Q*Real.sqrt X+8*X)^2 at raw
  change (∑ i ∈ classes P, w i*(relativeResidual i (v i))^2) ≤ 2*(2*((J:ℝ)+1)*Q*Real.sqrt X+8*X)^2+8*X^2/Q
  calc
    _ ≤ _ := total
    _ ≤ 2*(2*((J:ℝ)+1)*Q*Real.sqrt X+8*X)^2+2*(4*X^2/Q) :=
      add_le_add (mul_le_mul_of_nonneg_left raw (by norm_num)) (mul_le_mul_of_nonneg_left herror (by norm_num))
    _ = _ := by ring

theorem solution (Q J : ℕ) (hQ : 0 < Q) (P : Finset Nat.Primes)
    (hp : ∀ p ∈ P, Q < p.val ∧ p.val ≤ 2*Q) :
    (∀ v : PrimeClass → ℕ, (∀ i ∈ classes P, (v i)^2 ≤ 2^J) →
      (∑ i ∈ classes P, (i.1.val:ℝ)*(relativeResidual i (v i))^2) ≤ energyBound Q J) ∧
    ∀ T : ℝ, 0 ≤ T → (Q:ℝ)*T^2*
      ((exceptionalClasses P (2^J) (fun i v => T < |relativeResidual i v|)).card:ℝ) ≤ energyBound Q J := by
  classical
  refine ⟨allCutoffs Q J hQ P hp,?_⟩
  intro T hT
  let bad := exceptionalClasses P (2^J) (fun i v => T < |relativeResidual i v|)
  let witness := fun i : PrimeClass => ∃ v : ℕ, v^2 ≤ 2^J ∧ T < |relativeResidual i v|
  let v := fun i => if h : witness i then h.choose else 0
  have pick (i : PrimeClass) (hi : witness i) : (v i)^2 ≤ 2^J ∧ T < |relativeResidual i (v i)| := by
    simpa only [v,dif_pos hi] using hi.choose_spec
  have hcap (i : PrimeClass) (_ : i ∈ classes P) : (v i)^2 ≤ 2^J := by
    by_cases yes : witness i
    · exact (pick i yes).1
    · simp [v,yes]
  have sub : bad ⊆ classes P := filter_subset _ _
  have point (i : PrimeClass) (hi : i ∈ bad) : (Q:ℝ)*T^2 ≤ (i.1.val:ℝ)*(relativeResidual i (v i))^2 := by
    have h := (mem_filter.mp hi).2
    have hh : witness i := h
    have hq : (Q:ℝ) ≤ i.1.val := by exact_mod_cast (hp i.1 (mem_sigma.mp (sub hi)).1).1.le
    apply mul_le_mul hq _ (sq_nonneg _) (Nat.cast_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ hT (pick i hh).2.le 2
  calc
    _ = ∑ _i ∈ bad, (Q:ℝ)*T^2 := by simp [bad,mul_comm]
    _ ≤ ∑ i ∈ bad, (i.1.val:ℝ)*(relativeResidual i (v i))^2 := sum_le_sum point
    _ ≤ ∑ i ∈ classes P, (i.1.val:ℝ)*(relativeResidual i (v i))^2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)
    _ ≤ _ := allCutoffs Q J hQ P hp v hcap
