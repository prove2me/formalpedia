-- Prove2me | solution 1 for GRH.coprime_moebius_reciprocal_sums_decay_logarithmically
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T06:50:42.572417+00:00
-- url     : https://prove2.me/submissions/b73a3363-e64e-4682-b876-64d7495c96e8

import Theorems.hex_8d.hex_e0.Thm_GRH_unconditional_logarithmic_saving_in_reduced_moebius_progressions
import Theorems.hex_28.hex_f8.Thm_Helfgott_moebius_reciprocal_el_marraki_bound
import Theorems.hex_ad.hex_e3.Thm_Helfgott_coprime_mobius_reciprocal_le_one
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Topology GRH.LogarithmicMoebius MeasureTheory
open scoped Classical Interval

private noncomputable def harm (q U : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 U, if n.Coprime q then (ArithmeticFunction.moebius n : ℝ)/n else 0
private noncomputable def mert (U : ℕ) : ℝ := ∑ n ∈ Icc 1 U, (ArithmeticFunction.moebius n : ℝ)

private theorem harmBound (q U : ℕ) : |harm q U| ≤ 1 := Helfgott.coprime_mobius_reciprocal_le_one q U
private theorem scalePos (N : ℕ) : 0 < scale N := by
  unfold scale
  linarith [Real.log_nonneg (by simp : (1:ℝ) ≤ (N:ℝ)+1)]

private theorem base : ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, |harm 1 N| * scale N ≤ D := by
  obtain ⟨C,hC,hm⟩ := GRH.unconditional_logarithmic_saving_in_reduced_moebius_progressions 1
  have hs (n : ℕ) : |mert n| * scale n ≤ C*(n:ℝ) := by
    have e : residue ((1 : (ZMod 1)ˣ) : ZMod 1) n = mert n := by
      unfold residue mert
      rw [show Icc 1 n = Ioc 0 n by ext k; simp; omega]
      apply sum_congr rfl
      intro k _
      exact if_pos (Subsingleton.elim ..)
    simpa only [e] using (hm 1 n).2
  have ht (n : ℕ) : |mert n| ≤ (n:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ) := sum_le_sum (fun k _ => by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=k)))
      _ = _ := by simp
  let f := fun t : ℝ => |mert ⌊t⌋₊|/t
  have measurable_f : Measurable f :=
    (continuous_abs.measurable.comp ((measurable_of_countable mert).comp Nat.measurable_floor)).div measurable_id
  have fsmall (t : ℝ) (ht1 : 1 ≤ t) : f t ≤ 1 := (div_le_one₀ (by linarith)).mpr
    ((ht _).trans (Nat.floor_le (by linarith)))
  have fsaved (t : ℝ) (ht1 : 1 ≤ t) : f t*(1+Real.log t) ≤ C := by
    have hpos : 0 < t := by linarith
    have hl : 1+Real.log t ≤ scale ⌊t⌋₊ := add_le_add le_rfl
      (Real.log_le_log hpos (Nat.lt_floor_add_one t).le)
    dsimp [f]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hpos).mpr
    exact (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans
      ((hs _).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hpos.le) hC))
  have hInt (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    apply IntegrableOn.of_bound measure_Ioc_lt_top measurable_f.aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht'
    have h := ha.trans ht'.1.le
    have hpos : 0 ≤ f t := div_nonneg (abs_nonneg _) (by linarith)
    simpa only [Real.norm_eq_abs,abs_of_nonneg hpos] using fsmall t h
  refine ⟨3*C+12,by linarith,fun N => ?_⟩
  by_cases hz : N=0
  · subst N
    simp only [harm,Icc_eq_empty_of_lt (by decide : 0<1),sum_empty,abs_zero,zero_mul]
    linarith
  let x : ℝ := N
  let r := Real.sqrt x
  have hx : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
  have hx0 : 0 < x := by linarith
  have hr1 : 1 ≤ r := by simpa [r] using Real.sqrt_le_sqrt hx
  have hr : 0 < r := by linarith
  have hr2 : r^2=x := Real.sq_sqrt hx0.le
  have hrx : r ≤ x := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  let L := scale N
  have hL := (scalePos N).le
  have hLn : L ≤ 2+Real.log x := by
    have he : x+1 ≤ 2*x := by linarith
    have h := Real.log_le_log (by positivity) he
    rw [Real.log_mul (by norm_num) hx0.ne'] at h
    change 1+Real.log (x+1) ≤ _
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlog : Real.log x ≤ 2*r := by
    rw [← hr2,Real.log_pow,Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos hr]
  have hLr : L ≤ 4*r := by linarith
  have hLlog : L ≤ 2*(1+Real.log r) := by
    rw [← hr2,Real.log_pow,Nat.cast_ofNat] at hLn
    linarith only [hLn]
  have hd : 0 < 1+Real.log r := by linarith [Real.log_nonneg hr1]
  have i1 : (∫ t in (1:ℝ)..r, f t) ≤ r := by
    have e := intervalIntegral.integral_mono_on hr1 (hInt 1 r le_rfl hr1)
      (intervalIntegrable_const (c:=(1:ℝ))) (fun t ht' => fsmall t ht'.1)
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at e
    exact e.trans (by linarith)
  have i2 : (∫ t in r..x, f t) ≤ x*(C/(1+Real.log r)) := by
    have e := intervalIntegral.integral_mono_on hrx (hInt r x hr1 hrx)
      (intervalIntegrable_const (c:=C/(1+Real.log r))) (fun t ht' => by
        apply (le_div_iff₀ hd).mpr
        have htpos : 0 ≤ f t := div_nonneg (abs_nonneg _) (hr.le.trans ht'.1)
        exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.log_le_log hr ht'.1)) htpos).trans
          (fsaved t (hr1.trans ht'.1)))
    rw [intervalIntegral.integral_const,smul_eq_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hC hd.le))
  have inte : (∫ t in (1:ℝ)..x, f t) ≤ r+x*(C/(1+Real.log r)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hInt 1 r le_rfl hr1) (hInt r x hr1 hrx)]
    exact add_le_add i1 i2
  have boundInt : (∫ t in (1:ℝ)..x, f t)/x*L ≤ 4+2*C := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hx0).mpr
    have v : C/(1+Real.log r)*L ≤ 2*C := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hd).mpr
      calc C*L ≤ C*(2*(1+Real.log r)) := mul_le_mul_of_nonneg_left hLlog hC
           _ = _ := by ring
    have rv : r*L ≤ 4*x := by nlinarith only [mul_le_mul_of_nonneg_left hLr hr.le,hr2]
    exact (mul_le_mul_of_nonneg_right inte hL).trans (by
      nlinarith only [rv,mul_le_mul_of_nonneg_left v hx0.le])
  have boundLog : Real.log x/x*L ≤ 8 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hx0).mpr
    have hh := mul_le_mul hlog hLr hL (by linarith : 0 ≤ 2*r)
    nlinarith only [hh,hr2]
  have boundM : |mert N|/x*L ≤ C := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hx0).mpr (hs N)
  have e := Helfgott.moebius_reciprocal_el_marraki_bound x hx
  have hf : ⌊x⌋₊=N := Nat.floor_natCast N
  rw [hf] at e
  have eh : harm 1 N=∑ n ∈ Icc 1 N, (ArithmeticFunction.moebius n : ℝ)/n := by simp [harm]
  rw [eh]
  change |∑ n ∈ Icc 1 N, (ArithmeticFunction.moebius n : ℝ)/n| ≤
    |mert N|/x+(∫ t in (1:ℝ)..x, f t)/x+Real.log x/x at e
  exact (mul_le_mul_of_nonneg_right e hL).trans (by dsimp only [L] at *;linarith only [boundM,boundInt,boundLog])

/- The prime-multiple reindexing and Möbius factorization are from the verified
prime-square identity https://prove2.me/submissions/ee3f3cdf-1dd7-484d-9427-d6451ad0a244 . -/
private theorem sumMultiples {R : Type*} [AddCommMonoid R] (p N : ℕ) (hp : 0 < p) (f : ℕ → R) :
    (∑ k ∈ (range (N+1)).filter (fun k => p ∣ k), f k) =
      ∑ k ∈ range (N/p+1), f (p*k) := by
  refine sum_nbij' (i:=fun k => k/p) (j:=fun k => p*k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1))))
  · intro k hk
    have h := (Nat.le_div_iff_mul_le hp).mp (Nat.lt_succ_iff.mp (mem_range.mp hk))
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (by simpa only [mul_comm] using h)),
      dvd_mul_right ..⟩
  · intro k hk
    exact Nat.mul_div_cancel' (mem_filter.mp hk).2
  · intro k _
    exact Nat.mul_div_cancel_left k hp
  · intro k hk
    rw [Nat.mul_div_cancel' (mem_filter.mp hk).2]

private theorem primeMu (p n : ℕ) (hp : p.Prime) :
    ArithmeticFunction.moebius (p*n) = if p ∣ n then 0 else -ArithmeticFunction.moebius n := by
  by_cases h : p ∣ n
  · rw [if_pos h]
    apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    intro hs
    exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (Nat.mul_dvd_mul_left p h)
  · rw [if_neg h, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (hp.coprime_iff_not_dvd.mpr h), ArithmeticFunction.moebius_apply_prime hp,neg_one_mul]

private theorem primeStep (p q U : ℕ) (hp : p.Prime) :
    |harm (p*q) U| ≤ |harm q U|+|harm (p*q) (U/p)|/(p:ℝ) := by
  classical
  by_cases hq : p ∣ q
  · have eq (n : ℕ) : n.Coprime (p*q) ↔ n.Coprime q :=
      ⟨fun h => (Nat.coprime_mul_iff_right.mp h).2,fun h => Nat.coprime_mul_iff_right.mpr
        ⟨h.coprime_dvd_right hq,h⟩⟩
    have e : harm (p*q) U = harm q U := by simp only [harm,eq]
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  let f := fun n : ℕ => (ArithmeticFunction.moebius n : ℝ)/n
  let g := fun n : ℕ => if n.Coprime q then f n else 0
  have pref (d V : ℕ) : harm d V = ∑ n ∈ range (V+1), if n.Coprime d then f n else 0 := by
    have hi : range (V+1)=insert 0 (Icc 1 V) := by ext n;simp;omega
    rw [hi,sum_insert (by simp)]
    simp [f,harm]
  have eqp (k : ℕ) : k.Coprime p ↔ ¬p ∣ k := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
  have skip (k : ℕ) : (if ¬p ∣ k then g k else 0) = if k.Coprime (p*q) then f k else 0 := by
    simp only [Nat.coprime_mul_iff_right,eqp]
    by_cases hd : p ∣ k <;> simp [g,hd]
  have ev (k : ℕ) : g (p*k) = -(if k.Coprime (p*q) then f k else 0)/(p:ℝ) := by
    have hc : p.Coprime q := hp.coprime_iff_not_dvd.mpr hq
    dsimp only [g,f]
    rw [primeMu p k hp]
    by_cases hk : k.Coprime q
    · have left := Nat.coprime_mul_iff_left.mpr ⟨hc,hk⟩
      rw [if_pos left]
      by_cases hd : p ∣ k
      · have right : ¬k.Coprime (p*q) := fun h => (eqp k).mp (Nat.coprime_mul_iff_right.mp h).1 hd
        simp only [if_pos hd,if_neg right,Int.cast_zero,zero_div,neg_zero]
      · have right := Nat.coprime_mul_iff_right.mpr ⟨(eqp k).mpr hd,hk⟩
        rw [if_pos right,if_neg hd,Int.cast_neg,Nat.cast_mul]
        ring
    · have left : ¬(p*k).Coprime q := fun h => hk (Nat.coprime_mul_iff_left.mp h).2
      have right : ¬k.Coprime (p*q) := fun h => hk (Nat.coprime_mul_iff_right.mp h).2
      simp only [if_neg left,if_neg right,neg_zero,zero_div]
  have sum := sum_filter_add_sum_filter_not (range (U+1)) (fun n => p ∣ n) g
  rw [sumMultiples p U hp.pos] at sum
  simp_rw [ev] at sum
  rw [← sum_div,sum_neg_distrib,sum_filter] at sum
  simp_rw [skip] at sum
  rw [← pref (p*q) (U/p),← pref (p*q) U] at sum
  change _=∑ n ∈ range (U+1), if n.Coprime q then f n else 0 at sum
  rw [← pref q U] at sum
  rw [neg_div] at sum
  have recurrence : harm (p*q) U=harm q U+harm (p*q) (U/p)/(p:ℝ) := by linarith only [sum]
  rw [recurrence]
  simpa only [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p)] using
    abs_add_le (harm q U) (harm (p*q) (U/p)/(p:ℝ))

private theorem allModuli (q : ℕ) (hq : 0<q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ U : ℕ, |harm q U| * scale U ≤ K := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h1 : q=1
    · simpa only [h1] using base
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨d,rfl⟩ := hd
    have hd0 : 0<d := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
    have hlt : d<p*d := by
      calc d = 1*d := (one_mul _).symm
           _ < _ := (Nat.mul_lt_mul_right hd0).mpr hp.one_lt
    obtain ⟨C,hC,hb⟩ := ih d hlt hd0
    let K := 2*(C+Real.log p)+1
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have lp : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by linarith)
    have hK : 0 ≤ K := by dsimp [K];linarith
    refine ⟨K,hK,fun U => ?_⟩
    induction U using Nat.strong_induction_on with
    | h U ihU =>
      by_cases hzero : U=0
      · subst U
        simp only [harm,Icc_eq_empty_of_lt (by decide : 0<1),sum_empty,abs_zero,zero_mul]
        exact hK
      have hdiv := ihU (U/p) (Nat.div_lt_self (Nat.pos_of_ne_zero hzero) hp.one_lt)
      have hU : scale U ≤ scale (U/p)+Real.log p := by
        have hh := (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self (U/p))
        have e : (U:ℝ)+1 ≤ (((U/p : ℕ):ℝ)+1)*(p:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hh
        have hl := Real.log_le_log (by positivity) e
        rw [Real.log_mul (by positivity) (by exact_mod_cast hp.ne_zero)] at hl
        unfold scale
        linarith
      have hi := harmBound (p*d) (U/p)
      have small : |harm (p*d) (U/p)| * scale U ≤ K+Real.log p := by
        calc
          _ ≤ |harm (p*d) (U/p)| *(scale (U/p)+Real.log p) := mul_le_mul_of_nonneg_left hU (abs_nonneg _)
          _ ≤ _ := by rw [mul_add]; exact add_le_add hdiv ((mul_le_mul_of_nonneg_right hi lp).trans_eq (one_mul _))
      have step := mul_le_mul_of_nonneg_right (primeStep p d U hp) (scalePos U).le
      apply step.trans
      rw [add_mul,div_mul_eq_mul_div]
      calc
        _ ≤ C+(K+Real.log p)/(p:ℝ) := add_le_add (hb U) (div_le_div_of_nonneg_right small (Nat.cast_nonneg _))
        _ ≤ C+(K+Real.log p)/2 := add_le_add le_rfl
          (div_le_div_of_nonneg_left (add_nonneg hK lp) (by norm_num) hp2)
        _ ≤ K := by dsimp [K]; linarith

theorem solution (q : ℕ) [NeZero q] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ U : ℕ, |GRH.reducedMoebiusHarmonic q U| * scale U ≤ K := by
  have eq (U : ℕ) : GRH.reducedMoebiusHarmonic q U=harm q U := by
    unfold GRH.reducedMoebiusHarmonic harm
    rw [show Icc 1 U = Ioc 0 U by ext k; simp; omega]
    simp only [ZMod.isUnit_iff_coprime]
  simpa only [eq] using allModuli q (NeZero.pos q)
