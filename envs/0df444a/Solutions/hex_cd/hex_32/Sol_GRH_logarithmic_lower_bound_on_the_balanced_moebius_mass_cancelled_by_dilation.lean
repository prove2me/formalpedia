-- Prove2me | solution 1 for GRH.logarithmic_lower_bound_on_the_balanced_moebius_mass_cancelled_by_dilation
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T19:33:46.104007+00:00
-- url     : https://prove2.me/submissions/52e50484-e6e5-476b-9b9f-d3a5f9290aaa

import Definitions.hex_57.hex_9a.Def_GRH_RoughMoebiusPairs
import Theorems.hex_4c.hex_9e.Thm_GRH_balanced_moebius_product_coefficients_on_rough_multiples
import Theorems.hex_fb.hex_b2.Thm_GRH_many_primes_above_the_fourth_root_in_each_reduced_residue
import Theorems.hex_43.hex_8c.Thm_GRH_exact_prime_dilation_cancellation_in_centered_balanced_factors
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter GRH.BalancedMoebius GRH.RoughMoebiusPairs GRH.FactorialMoebius
open scoped Classical

private theorem unordered {s t v w : ℕ} (sP : s.Prime) (vP : v.Prime) (wP : w.Prime)
    (eq : s*t=v*w) : (s=v ∧ t=w) ∨ (s=w ∧ t=v) := by
  have h : s ∣ v*w := eq ▸ dvd_mul_right s t
  rcases sP.dvd_mul.mp h with ds | ds
  · have sv := (Nat.prime_dvd_prime_iff_eq sP vP).mp ds
    subst v
    exact Or.inl ⟨rfl,Nat.eq_of_mul_eq_mul_left sP.pos eq⟩
  · have sw := (Nat.prime_dvd_prime_iff_eq sP wP).mp ds
    subst w
    exact Or.inr ⟨rfl,Nat.eq_of_mul_eq_mul_left sP.pos (eq.trans (Nat.mul_comm ..))⟩

private theorem products {q : ℕ} (a : ZMod q) (p u : ℕ) (hp : p.Prime) (pv : p≤u.sqrt) :
    ((primeBlock (1:ZMod q) u.sqrt (u/p)).card:ℝ)*((primeBlock a u.sqrt (u/p)).card:ℝ) ≤
      mass a p u.sqrt (u^2) := by
  let V := u.sqrt
  let x := u/p
  let P := primeBlock (1:ZMod q) V x
  let Q := primeBlock a V x
  let T := P ×ˢ Q
  let f (z : ℕ×ℕ) := z.1*z.2
  let S := T.image f
  have vx : 1≤V := hp.one_le.trans pv
  have xu : x≤u := Nat.div_le_self .. 
  have info (s t : ℕ) (hs : s∈P) (ht : t∈Q) :
      s*t∈bases p V (u^2) ∧
      |term a V (s*t)|=(if s=t then (1:ℝ) else 2) := by
    obtain ⟨si,sP,sA⟩ := mem_filter.mp hs
    obtain ⟨ti,tP,tA⟩ := mem_filter.mp ht
    obtain ⟨vs,sx⟩ := mem_Ioc.mp si
    obtain ⟨vt,tx⟩ := mem_Ioc.mp ti
    have roughness : rough V (s*t) := by
      intro v vp dv
      rcases vp.dvd_mul.mp dv with ds | dt
      · exact ((Nat.prime_dvd_prime_iff_eq vp sP).mp ds).symm ▸ vs
      · exact ((Nat.prime_dvd_prime_iff_eq vp tP).mp dt).symm ▸ vt
    have lo : V<s*t := vs.trans_le (by simpa using Nat.mul_le_mul_left s tP.one_le)
    have hi : s*t≤u^2/p := by
      apply (Nat.le_div_iff_mul_le hp.pos).mpr
      have h := Nat.mul_le_mul ((Nat.le_div_iff_mul_le hp.pos).mp sx) (tx.trans xu)
      simpa only [pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
    have r1 : rad 1=1 := by simp [rad]
    have rp : rad p=p := Nat.prod_primeFactors_of_squarefree hp.squarefree
    have nz : s*t≠0 := Nat.mul_ne_zero sP.ne_zero tP.ne_zero
    have base : s*t∈bases p V (u^2) := by
      apply mem_filter.mpr
      refine ⟨mem_Ioc.mpr ⟨lo,hi⟩,pv,fun d => (not_lt_of_ge pv) (roughness p hp d),1,?_,?_⟩
      · exact Nat.mem_divisors.mpr ⟨one_dvd _,nz⟩
      · simpa [r1,rp] using And.intro (Nat.coprime_one_left (s*t)) ⟨roughness,vx,pv⟩
    have g := GRH.balanced_moebius_product_coefficients_on_rough_multiples.2.1 V 1 (s*t)
      one_ne_zero roughness (Nat.coprime_one_left _) (by simpa only [r1] using vx) (by simpa using lo)
    have hit : ((s*t:ℕ):ZMod q)=a := by rw [Nat.cast_mul,sA,tA,one_mul]
    simp only [one_mul,mu,ArithmeticFunction.moebius_apply_one,Int.cast_one] at g
    refine ⟨base,?_⟩
    simp only [term,if_pos hit,g]
    by_cases eq : s=t
    · subst t
      simp only [if_true,←pow_two,ArithmeticFunction.moebius_apply_prime_pow sP (by decide : 2≠0)]
      norm_num
    · rw [if_neg eq,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime ((Nat.coprime_primes sP tP).mpr eq),
        ArithmeticFunction.moebius_apply_prime sP,ArithmeticFunction.moebius_apply_prime tP]
      norm_num
  have sub : S ⊆ bases p V (u^2) := by
    intro n hn
    obtain ⟨⟨s,t⟩,h,rfl⟩ := mem_image.mp hn
    exact (info s t (mem_product.mp h).1 (mem_product.mp h).2).1
  have count (n : ℕ) (hn : n∈S) :
      (((T.filter (fun z => f z=n)).card):ℝ) ≤ |term a V n| := by
    obtain ⟨⟨s,t⟩,h,rfl⟩ := mem_image.mp hn
    obtain ⟨hs,ht⟩ := mem_product.mp h
    change _ ≤ |term a V (s*t)|
    rw [(info s t hs ht).2]
    have contain : T.filter (fun z => f z=f (s,t)) ⊆ {(s,t),(t,s)} := by
      intro z hz
      obtain ⟨mem,eq⟩ := mem_filter.mp hz
      obtain ⟨z1,z2⟩ := z
      obtain ⟨h1,h2⟩ := mem_product.mp mem
      rcases unordered (mem_filter.mp h1).2.1 (mem_filter.mp hs).2.1 (mem_filter.mp ht).2.1 eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp
      · simp
    have bd := card_le_card contain
    by_cases e : s=t
    · subst t
      simp only [if_true]
      exact_mod_cast (by simpa using bd : (T.filter (fun z => f z=f (s,s))).card≤1)
    · rw [if_neg e]
      have dv : (s,t)≠(t,s) := fun h => e (congrArg Prod.fst h)
      exact_mod_cast (by simpa [dv] using bd : (T.filter (fun z => f z=f (s,t))).card≤2)
  have ct : (T.card:ℝ)=∑ n ∈ S, ((T.filter (fun z => f z=n)).card:ℝ) := by
    exact_mod_cast card_eq_sum_card_image f T
  calc
    _ = (T.card:ℝ) := by simp [T,P,Q,V,x]
    _ ≤ ∑ n ∈ S, |term a V n| := ct.trans_le (sum_le_sum count)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => abs_nonneg _)

private theorem bound (q : ℕ) [NeZero q] (p : ℕ) (hp : p.Prime) :
    ∀ᶠ u : ℕ in atTop, ∀ a : (ZMod q)ˣ,
      (u:ℝ)^2 ≤ (4*(p:ℝ)*(q.totient:ℝ)*(1+Real.log ((u:ℝ)+1)))^2*
        mass (a:ZMod q) p u.sqrt (u^2) := by
  filter_upwards [eventually_ge_atTop (p*p),GRH.many_primes_above_the_fourth_root_in_each_reduced_residue q p hp.pos] with u hpu dens
  intro a
  have pv : p≤u.sqrt := Nat.le_sqrt.mpr hpu
  let L := 4*(p:ℝ)*(q.totient:ℝ)*(1+Real.log ((u:ℝ)+1))
  let P : ℝ := (primeBlock (1:ZMod q) u.sqrt (u/p)).card
  let A : ℝ := (primeBlock (a:ZMod q) u.sqrt (u/p)).card
  have one : (u:ℝ) ≤ L*P := by simpa only [Units.val_one] using dens 1
  have other : (u:ℝ) ≤ L*A := dens a
  have both := mul_le_mul one other (Nat.cast_nonneg u) ((Nat.cast_nonneg u).trans one)
  have h := mul_le_mul_of_nonneg_left (products (a:ZMod q) p u hp pv) (sq_nonneg L)
  change (u:ℝ)^2≤L^2*_
  change L^2*(P*A)≤_ at h
  linarith only [both,h]

private theorem logPower (θ K : ℝ) (hθ : θ<1) (hK : 0<K) :
    ∀ᶠ u : ℕ in atTop,
      K*((u:ℝ)^2+1)^θ*(1+Real.log ((u:ℝ)+1))^2 < (u:ℝ)^2 := by
  let v := max θ 0
  let r := (1-v)/2
  have v0 : 0≤v := le_max_right .. 
  have v1 : v<1 := max_lt hθ zero_lt_one
  have r0 : 0<r := by dsimp [r];linarith
  have ht : Tendsto (fun u : ℕ => (u:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hlog := ((isLittleO_log_rpow_atTop r0).comp_tendsto ht).bound (show (0:ℝ)<1 by norm_num)
  have power := (tendsto_rpow_atTop (sub_pos.mpr v1)).comp ht
  filter_upwards [hlog,power.eventually_gt_atTop (16*K),eventually_ge_atTop (1:ℕ)] with u hl hv h1
  let U := (u:ℝ)+1
  have up : (1:ℝ)≤u := by exact_mod_cast h1
  have U1 : 1≤U := by dsimp [U];linarith
  have U0 : 0<U := zero_lt_one.trans_le U1
  have log0 := Real.log_nonneg U1
  have root1 : 1≤U^r := Real.one_le_rpow U1 r0.le
  change ‖Real.log U‖ ≤ 1*‖U^r‖ at hl
  rw [one_mul,Real.norm_eq_abs,abs_of_nonneg log0,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg U0.le _)] at hl
  have ll : (1+Real.log U)^2 ≤ (2*U^r)^2 := by gcongr; linarith
  have cap : ((u:ℝ)^2+1)^θ ≤ U^(2*v) := by
    calc
      _ ≤ ((u:ℝ)^2+1)^v := Real.rpow_le_rpow_of_exponent_le (by nlinarith only [sq_nonneg (u:ℝ)]) (le_max_left ..)
      _ ≤ (U^2)^v := Real.rpow_le_rpow (by positivity) (by dsimp [U];nlinarith only [up]) v0
      _ = U^(2*v) := by rw [←Real.rpow_natCast_mul U0.le];norm_num
  have rate := mul_le_mul cap ll (sq_nonneg _) (Real.rpow_nonneg U0.le _)
  have prod : U^(2*v)*(2*U^r)^2=4*U^(1+v) := by
    have eq : U^(2*v)*(U^r)^2=U^(1+v) := by
      rw [←Real.rpow_mul_natCast U0.le,←Real.rpow_add U0]
      congr 1;dsimp [r];ring
    nlinarith only [eq]
  change 16*K<U^(1-v) at hv
  have step := mul_lt_mul_of_pos_right hv (Real.rpow_pos_of_pos U0 (1+v))
  have idpow : U^(1-v)*U^(1+v)=U^2 := by
    rw [←Real.rpow_add U0,show 1-v+(1+v)=(2:ℝ) by ring,Real.rpow_two]
  rw [idpow] at step
  rw [prod] at rate
  have ub : U^2≤4*(u:ℝ)^2 := by dsimp [U];nlinarith only [up,sq_nonneg ((u:ℝ)-1)]
  have calcK := mul_le_mul_of_nonneg_left rate hK.le
  change K*((u:ℝ)^2+1)^θ*(1+Real.log U)^2 < (u:ℝ)^2
  linarith only [calcK,step,ub]

theorem solution :
    (∀ (q : ℕ) (a : ZMod q) (p u : ℕ), p.Prime → p≤u.sqrt →
      ((primeBlock (1:ZMod q) u.sqrt (u/p)).card:ℝ)*((primeBlock a u.sqrt (u/p)).card:ℝ) ≤
        mass a p u.sqrt (u^2)) ∧
    (∀ (q : ℕ) [NeZero q] (p : ℕ), p.Prime →
      ∀ᶠ u : ℕ in atTop, ∀ a : (ZMod q)ˣ,
        (u:ℝ)^2 ≤ (4*(p:ℝ)*(q.totient:ℝ)*(1+Real.log ((u:ℝ)+1)))^2*
          mass (a:ZMod q) p u.sqrt (u^2)) ∧
    (∀ (q : ℕ) [NeZero q] (p : ℕ), p.Prime → (p:ZMod q)=1 →
      ∀ θ B : ℝ, θ<1 → ∀ᶠ u : ℕ in atTop, ∀ a : (ZMod q)ˣ,
        B*((u:ℝ)^2+1)^θ < (∑ n ∈ removed p u.sqrt (u^2), max (term (a:ZMod q) u.sqrt n) 0) ∧
        B*((u:ℝ)^2+1)^θ < (∑ n ∈ removed p u.sqrt (u^2), max (-term (a:ZMod q) u.sqrt n) 0)) := by
  refine ⟨fun _ a => products a,bound,?_⟩
  intro q _ p hp ha θ B hθ
  let C := 4*(p:ℝ)*(q.totient:ℝ)
  let D := max B 1
  have cp : 0<C := by dsimp [C];have := hp.pos;have := Nat.totient_pos.mpr (NeZero.pos q);positivity
  have dp : 0<D := zero_lt_one.trans_le (le_max_right ..)
  filter_upwards [bound q p hp,logPower θ (D*C^2) hθ (mul_pos dp (sq_pos_of_pos cp))] with u high low
  intro a
  have ident := GRH.exact_prime_dilation_cancellation_in_centered_balanced_factors.1 q (a:ZMod q) p u.sqrt (u^2) hp ha
  rw [ident.2.1,ident.2.2.1,and_self]
  let L := 1+Real.log ((u:ℝ)+1)
  have lp : 0<L := by
    have x := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) u] : 1≤(u:ℝ)+1)
    dsimp [L];linarith
  have massBound := high a
  change (u:ℝ)^2 ≤ (C*L)^2*mass (a:ZMod q) p u.sqrt (u^2) at massBound
  change D*C^2*((u:ℝ)^2+1)^θ*L^2 < (u:ℝ)^2 at low
  have cmp : B*((u:ℝ)^2+1)^θ≤D*((u:ℝ)^2+1)^θ :=
    mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (by positivity) _)
  apply cmp.trans_lt
  apply lt_of_mul_lt_mul_left (a:=(C*L)^2)
  · linarith only [low,massBound]
  · positivity
