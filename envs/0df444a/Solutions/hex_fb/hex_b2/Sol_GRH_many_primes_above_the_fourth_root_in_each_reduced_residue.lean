-- Prove2me | solution 1 for GRH.many_primes_above_the_fourth_root_in_each_reduced_residue
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T18:01:26.019658+00:00
-- url     : https://prove2.me/submissions/0d463bc3-71f7-4415-805d-48c238edba29

import Definitions.hex_57.hex_9a.Def_GRH_RoughMoebiusPairs
import Theorems.hex_53.hex_ba.Thm_GRH_all_moduli_siegel_walfisz_logarithmic_envelopes_and_divisor_quotients
import Theorems.hex_3d.hex_79.Thm_GRH_prime_power_excess_in_a_progression_is_uniformly_square_root
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset Filter GRH.BalancedMoebius GRH.RoughMoebiusPairs GRH.FactorialMoebius
open GRH.LogarithmicMoebius GRH.SplitPrimeLower ArithmeticFunction
open scoped Classical

private theorem scale_pos (u : ℕ) : 0<scale u := by
  have h : 0≤Real.log ((u:ℝ)+1) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) u])
  unfold scale
  linarith

private theorem upper {q : ℕ} (a : ZMod q) {u V x : ℕ} (hx : x≤u) {K : ℝ}
    (hk : mangoldtWeight 1 x - primeWeight 1 x≤K*Real.sqrt x) :
    psi a x ≤ K*Real.sqrt x + (V+(primeBlock a V x).card:ℝ)*scale u := by
  let J := Ioc 0 x
  let B := primeBlock a V x
  let L := scale u
  have L0 : 0≤L := (scale_pos _).le
  have estimate (n : ℕ) (hn : n∈J) :
      (if (n:ZMod q)=a then vonMangoldt n else 0) ≤
      vonMangoldt n-(if n.Prime then Real.log n else 0) +
      (if n≤V then L else 0) + (if n∈B then L else 0) := by
    obtain ⟨np,nx⟩ := mem_Ioc.mp hn
    have hl : Real.log n ≤ L := by
      have b : (n:ℝ)≤(u:ℝ)+1 := by exact_mod_cast (show n≤u+1 by omega)
      exact (Real.log_le_log (by exact_mod_cast np) b).trans (by dsimp [L,scale];linarith)
    by_cases prime : n.Prime
    · rw [vonMangoldt_apply_prime prime,if_pos prime,sub_self,zero_add]
      by_cases hit : (n:ZMod q)=a
      · rw [if_pos hit]
        by_cases v : n≤V
        · rw [if_pos v]
          exact hl.trans (le_add_of_nonneg_right (by split <;> positivity))
        · have mem : n∈B := mem_filter.mpr ⟨mem_Ioc.mpr ⟨not_le.mp v,nx⟩,prime,hit⟩
          simpa [v,mem] using hl
      · rw [if_neg hit]
        exact add_nonneg (by split <;> positivity) (by split <;> positivity)
    · rw [if_neg prime,sub_zero]
      have b : (if (n:ZMod q)=a then vonMangoldt n else 0)≤vonMangoldt n := by
        split <;> simp [vonMangoldt_nonneg]
      exact (b.trans (le_add_of_nonneg_right (by split <;> positivity))).trans
        (le_add_of_nonneg_right (by split <;> positivity))
  have allExcess : (∑ n ∈ J, (vonMangoldt n-(if n.Prime then Real.log n else 0))) =
      mangoldtWeight 1 x - primeWeight 1 x := by
    simp only [J,mangoldtWeight,primeWeight,show Icc 1 x = Ioc 0 x from Icc_succ_left_eq_Ioc 0 x,sum_sub_distrib,
      vonMangoldt.residueClass,Subsingleton.elim (α:=ZMod 1) _ 1,and_true]
    simp
  have small : (∑ n ∈ J, if n≤V then L else 0) ≤ (V:ℝ)*L := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ L0
    norm_cast
    have sub : J.filter (fun n => n≤V) ⊆ Ioc 0 V :=
      fun n hn => mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩
    simpa using card_le_card sub
  have big : (∑ n ∈ J, if n∈B then L else 0)=(B.card:ℝ)*L := by
    have eq : J.filter (·∈B)=B := by
      ext n
      refine ⟨fun hn => (mem_filter.mp hn).2,fun hn => mem_filter.mpr ⟨?_,hn⟩⟩
      obtain ⟨hi,_⟩ := mem_filter.mp hn
      obtain ⟨lo,hi⟩ := mem_Ioc.mp hi
      exact mem_Ioc.mpr ⟨by omega,hi⟩
    rw [←sum_filter,eq,sum_const,nsmul_eq_mul]
  have h := sum_le_sum estimate
  rw [sum_add_distrib,sum_add_distrib,allExcess,big] at h
  change (∑ n ∈ J, if (n:ZMod q)=a then vonMangoldt n else 0) ≤ _
  dsimp [L,B] at small h
  linarith only [h,hk,small]

private theorem drift (K c : ℝ) (hc : 0<c) :
    ∀ᶠ u : ℕ in atTop, 8*c*(K+scale u) ≤ Real.sqrt ((u:ℝ)+1) := by
  have ht : Tendsto (fun u : ℕ => (u:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hl := (isLittleO_log_rpow_atTop (by norm_num : 0<(1/2:ℝ))).comp_tendsto ht
  have h := hl.bound (show 0<1/(16*c) by positivity)
  filter_upwards [h,(Real.tendsto_sqrt_atTop.comp ht).eventually_ge_atTop (16*c*(K+1))] with u hu hs
  have base : 1≤(u:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) u]
  have pl := Real.log_nonneg base
  change ‖Real.log ((u:ℝ)+1)‖ ≤ 1/(16*c)*‖((u:ℝ)+1)^(1/2:ℝ)‖ at hu
  rw [←Real.sqrt_eq_rpow,Real.norm_eq_abs,abs_of_nonneg pl,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at hu
  have cmp := mul_le_mul_of_nonneg_left hu (show 0≤16*c by positivity)
  have inv : 16*c*(1/(16*c))=1 := by field_simp
  rw [←mul_assoc,inv,one_mul] at cmp
  change 16*c*(K+1)≤Real.sqrt ((u:ℝ)+1) at hs
  unfold scale
  linarith only [cmp,hs]

theorem solution (q : ℕ) [NeZero q] (p : ℕ) (hp : 0<p) :
    ∀ᶠ u : ℕ in atTop, ∀ a : (ZMod q)ˣ,
      (u:ℝ) ≤ 4*(p:ℝ)*(q.totient:ℝ)*(1+Real.log ((u:ℝ)+1))*
        ((primeBlock (a:ZMod q) u.sqrt (u/p)).card:ℝ) := by
  obtain ⟨C,hC,psiEst⟩ := GRH.all_moduli_siegel_walfisz_logarithmic_envelopes_and_divisor_quotients.1 1
  obtain ⟨K,hK,excess⟩ := GRH.prime_power_excess_in_a_progression_is_uniformly_square_root
  let F : ℝ := q.totient
  let c : ℝ := p*F
  have Fp : 0<F := by dsimp [F];exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q))
  have pp : 0<(p:ℝ) := by exact_mod_cast hp
  have cp : 0<c := mul_pos pp Fp
  have ht : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have htL : Tendsto scale atTop atTop := tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp ht)
  have htX : Tendsto (fun u : ℕ => u/p) atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [eventually_ge_atTop (x*p)] with u hu using (Nat.le_div_iff_mul_le hp).mpr hu
  filter_upwards [drift K c cp,(htL.comp htX).eventually_ge_atTop (2*C*F),eventually_ge_atTop (1:ℕ)] with u small high u1
  intro a
  let x := u/p
  let D := ((primeBlock (a:ZMod q) u.sqrt x).card:ℝ)
  have xu : x≤u := Nat.div_le_self .. 
  have ur : (1:ℝ)≤u := by exact_mod_cast u1
  have px : (u:ℝ) ≤ (p:ℝ)*((x:ℝ)+1) := by exact_mod_cast (Nat.lt_mul_div_succ u hp).le
  have xL := scale_pos x
  have zz := psiEst q a x
  rw [pow_one] at zz
  let E := |psi (a:ZMod q) x-((x:ℝ)+1)/F|
  change E*scale x ≤ C*((x:ℝ)+1) at zz
  change 2*C*F ≤ scale x at high
  have ap := abs_nonneg (psi (a:ZMod q) x-((x:ℝ)+1)/F)
  have factor : (2*F*E)*scale x ≤ ((x:ℝ)+1)*scale x := by
    have bound := mul_le_mul_of_nonneg_left zz (show 0≤2*F by positivity)
    have scaleBound := mul_le_mul_of_nonneg_right high (show 0≤(x:ℝ)+1 by positivity)
    linarith only [bound,scaleBound]
  have delta := le_of_mul_le_mul_right factor xL
  have neg := neg_abs_le (psi (a:ZMod q) x-((x:ℝ)+1)/F)
  have buffer := mul_le_mul_of_nonneg_left neg (show 0≤2*F by positivity)
  have cancelF : 2*F*(((x:ℝ)+1)/F)=2*((x:ℝ)+1) := by field_simp
  change -E ≤ _ at neg
  change 2*F*(-E) ≤ _ at buffer
  have low : (x:ℝ)+1 ≤ 2*F*psi (a:ZMod q) x := by linarith only [delta,buffer,cancelF]
  have L0 := (scale_pos u).le
  let R := Real.sqrt ((u:ℝ)+1)
  have rx : Real.sqrt (x:ℝ) ≤ R := Real.sqrt_le_sqrt (by exact_mod_cast (show x≤u+1 by omega))
  have rv : (u.sqrt:ℝ)≤R := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast (Nat.sqrt_le' u).trans (Nat.le_succ _)
  have loss := add_le_add (mul_le_mul_of_nonneg_left rx hK) (mul_le_mul_of_nonneg_right rv L0)
  have gain := mul_le_mul_of_nonneg_right small (Real.sqrt_nonneg ((u:ℝ)+1))
  have rr : R^2=(u:ℝ)+1 := Real.sq_sqrt (by positivity)
  have low' := mul_le_mul_of_nonneg_left low pp.le
  have upper' := mul_le_mul_of_nonneg_left (upper (a:ZMod q) (V:=u.sqrt) xu (excess 1 x).2)
    (show 0≤2*c by positivity)
  have loss' := mul_le_mul_of_nonneg_left loss (show 0≤8*c by positivity)
  change 8*c*(K+scale u)*R≤R*R at gain
  change 2*c*psi (a:ZMod q) x≤2*c*(K*Real.sqrt x+((u.sqrt:ℝ)+D)*scale u) at upper'
  change (u:ℝ)≤4*(p:ℝ)*F*scale u*D
  dsimp only [c] at gain upper' loss'
  linarith only [px,ur,low',upper',loss',gain,rr]
