-- Prove2me | solution 1 for GRH.uniform_logarithmic_moebius_bounds_over_all_residue_classes
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T07:19:43.763275+00:00
-- url     : https://prove2.me/submissions/4d533917-50b3-4cbf-b455-dd27fe23cce9

import Theorems.hex_53.hex_ba.Thm_GRH_all_moduli_siegel_walfisz_logarithmic_envelopes_and_divisor_quotients
import Theorems.hex_ad.hex_e3.Thm_Helfgott_coprime_mobius_reciprocal_le_one
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Topology ArithmeticFunction GRH.LogarithmicMoebius
open scoped Classical

/- The reduced-class convolution and unweighting argument are from the fixed-modulus proof.
https://prove2.me/submissions/0e0662ae-ea84-4eff-8b41-859f42ec5397 -/
private noncomputable def logMu : ArithmeticFunction ℝ :=
  ⟨fun n => (ArithmeticFunction.moebius n : ℝ)*Real.log n,by simp⟩

private theorem logConvolution : logMu = -((ArithmeticFunction.moebius : ArithmeticFunction ℝ)*vonMangoldt) := by
  have e : logMu*(ArithmeticFunction.zeta : ArithmeticFunction ℝ) = -vonMangoldt := by
    ext n
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    exact ArithmeticFunction.sum_moebius_mul_log_eq
  calc
    logMu = (logMu*(ArithmeticFunction.zeta : ArithmeticFunction ℝ))*(ArithmeticFunction.moebius : ArithmeticFunction ℝ) := by
      rw [mul_assoc,ArithmeticFunction.coe_zeta_mul_coe_moebius,mul_one]
    _ = _ := by rw [e]; ring

/- Divisor-pair reindexing follows the public exact remainder proof
https://prove2.me/submissions/d3678297-aaf8-42d1-8177-c9a80f031779 . -/
private theorem weighted_convolution (n : ℕ) (w : ℕ → ℝ) (f g : ArithmeticFunction ℝ) :
    (∑ k ∈ Ioc 0 n, w k * (f * g) k) =
    ∑ d ∈ Ioc 0 n, f d * ∑ e ∈ Ioc 0 (n / d), w (d * e) * g e := by
  classical
  let box := (Ioc 0 n) ×ˢ (Ioc 0 n)
  calc
    _ = ∑ k ∈ Ioc 0 n, ∑ p ∈ box, if p.1 * p.2 = k then
          w (p.1 * p.2) * (f p.1 * g p.2) else 0 := by
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hk0, hkn⟩ := mem_Ioc.mp hk
      rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_eq_prod_filter_of_le hk0.ne' hkn,
        mul_sum, ← sum_filter]
      refine sum_congr rfl fun p hp => ?_
      rw [(mem_filter.mp hp).2]
    _ = ∑ p ∈ box, if p.1 * p.2 ≤ n then w (p.1 * p.2) * (f p.1 * g p.2) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      have hp' := mem_product.mp hp
      have hpos := Nat.mul_pos (mem_Ioc.mp hp'.1).1 (mem_Ioc.mp hp'.2).1
      simp [mem_Ioc, hpos]
    _ = _ := by
      rw [show box = _ from rfl, sum_product]
      refine sum_congr rfl fun d hd => ?_
      have hd0 := (mem_Ioc.mp hd).1
      rw [mul_sum]
      have heq : (Ioc 0 (n / d)) = (Ioc 0 n).filter (fun e => d * e ≤ n) := by
        ext e
        simp only [mem_Ioc, mem_filter]
        rw [Nat.le_div_iff_mul_le hd0, Nat.mul_comm e d]
        constructor
        · rintro ⟨he, h⟩
          exact ⟨⟨he, ((Nat.le_div_iff_mul_le hd0).mpr (by simpa [Nat.mul_comm] using h)).trans
            (Nat.div_le_self n d)⟩, h⟩
        · rintro ⟨⟨he, _⟩, h⟩
          exact ⟨he, h⟩
      rw [heq, sum_filter]
      apply sum_congr rfl
      intro e _
      dsimp only
      split_ifs <;> ring

private noncomputable def divided {q : ℕ} (a : (ZMod q)ˣ) (d : ℕ) : (ZMod q)ˣ :=
  if h : IsUnit (d : ZMod q) then h.unit⁻¹*a else 1

private theorem productRow {q : ℕ} (a : (ZMod q)ˣ) (d m : ℕ) :
    (∑ n ∈ Ioc 0 m, (if ((d*n : ℕ) : ZMod q) = (a : ZMod q) then (1:ℝ) else 0)*vonMangoldt n) =
    if IsUnit (d : ZMod q) then psi (divided a d : ZMod q) m else 0 := by
  classical
  by_cases h : IsUnit (d : ZMod q)
  · rw [if_pos h]
    unfold psi
    apply sum_congr rfl
    intro n _
    have eq : ((d*n : ℕ) : ZMod q) = (a : ZMod q) ↔ (n : ZMod q) = (divided a d : ZMod q) := by
      have lemma_u (u : (ZMod q)ˣ) : (u:ZMod q)*(n:ZMod q) = a ↔
          (n:ZMod q) = (↑u⁻¹:ZMod q)*(a:ZMod q) := by
        constructor
        · intro he
          calc
            _ = (↑u⁻¹ : ZMod q)*(↑u*(n:ZMod q)) := by simp [← mul_assoc]
            _ = _ := by rw [he]
        · intro he
          rw [he,← mul_assoc]
          simp
      simpa only [Nat.cast_mul,divided,dif_pos h,Units.val_mul,h.unit_spec] using lemma_u h.unit
    by_cases he : ((d*n : ℕ) : ZMod q) = (a : ZMod q)
    · simp [he,eq.mp he]
    · rw [if_neg he,if_neg (mt eq.mpr he),zero_mul]
  · rw [if_neg h]
    apply sum_eq_zero
    intro n _
    have e : ((d*n : ℕ) : ZMod q) ≠ (a : ZMod q) := by
      intro he
      rw [Nat.cast_mul] at he
      exact h (IsUnit.mul_iff.mp (he.symm ▸ a.isUnit)).1
    rw [if_neg e,zero_mul]

private theorem weightedBound {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (N : ℕ) :
    |residueLog (a : ZMod q) N| ≤ (∑ d ∈ Ioc 0 N,
       |psi (divided a d : ZMod q) (N/d)-(N:ℝ)/d/q.totient|) + (N:ℝ) := by
  classical
  let w := fun n : ℕ => if (n : ZMod q) = (a : ZMod q) then (1:ℝ) else 0
  let f := fun d : ℕ => if IsUnit (d : ZMod q) then (ArithmeticFunction.moebius d : ℝ) else 0
  let main := fun d : ℕ => (N:ℝ)/d/q.totient
  let v := fun d : ℕ => psi (divided a d : ZMod q) (N/d)
  have coeff : residueLog (a : ZMod q) N =
      -(∑ d ∈ Ioc 0 N, f d*v d) := by
    calc
      _ = ∑ n ∈ Ioc 0 N, w n*logMu n := by
        unfold residueLog
        apply sum_congr rfl
        intro n _
        dsimp [w,logMu]
        split_ifs <;> simp
      _ = -(∑ n ∈ Ioc 0 N, w n*((ArithmeticFunction.moebius : ArithmeticFunction ℝ)*vonMangoldt) n) := by
        rw [logConvolution,← sum_neg_distrib]
        apply sum_congr rfl
        intro n _
        simp
      _ = _ := by
        rw [weighted_convolution]
        congr 1
        apply sum_congr rfl
        intro d _
        change (ArithmeticFunction.moebius d : ℝ)*_ = _
        rw [show (∑ e ∈ Ioc 0 (N/d), w (d*e)*vonMangoldt e) = _ from productRow a d _]
        by_cases h : IsUnit (d : ZMod q) <;> simp [h,f,v]
  have hmain : ∑ d ∈ Ioc 0 N, f d*main d =
      ((N:ℝ)/q.totient)*GRH.reducedMoebiusHarmonic q N := by
    unfold GRH.reducedMoebiusHarmonic
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    by_cases h : IsUnit (d:ZMod q) <;> simp only [f,main,h,if_true,if_false,zero_mul,mul_zero]
    ring
  have hi : Ioc 0 N = Icc 1 N := by ext k; simp; omega
  have hh : |GRH.reducedMoebiusHarmonic q N| ≤ 1 := by
    simpa only [GRH.reducedMoebiusHarmonic,hi,ZMod.isUnit_iff_coprime] using
      Helfgott.coprime_mobius_reciprocal_le_one q N
  have hm : |∑ d ∈ Ioc 0 N, f d*main d| ≤ (N : ℝ) := by
    rw [hmain,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/q.totient)]
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (by
      rw [mul_one]
      exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)))
  have hab (d : ℕ) : |f d| ≤ 1 := by
    dsimp [f]
    split_ifs
    · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
    · norm_num
  rw [coeff,abs_neg]
  calc
    _ = |(∑ d ∈ Ioc 0 N, f d*(v d-main d)) + ∑ d ∈ Ioc 0 N, f d*main d| := by
      simp only [mul_sub,sum_sub_distrib,sub_add_cancel]
    _ ≤ |∑ d ∈ Ioc 0 N, f d*(v d-main d)| + |∑ d ∈ Ioc 0 N, f d*main d| := abs_add_le _ _
    _ ≤ (∑ d ∈ Ioc 0 N, |v d-main d|)+(N:ℝ) := by
      apply add_le_add _ hm
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro d _
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hab d)

private theorem logLoss (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (Real.log ((N:ℝ)+1)-Real.log n) ≤ (N:ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hi : Ioc 0 (N+1)=insert (N+1) (Ioc 0 N) := by ext n; simp; omega
    let D := Real.log (((N:ℝ)+1)+1) - Real.log ((N:ℝ)+1)
    have hD : ((N:ℝ)+1)*D ≤ 1 := by
      let t : ℝ := (N:ℝ)+1
      have hp : 0<t := by dsimp [t]; positivity
      change t*(Real.log (t+1)-Real.log t) ≤ 1
      rw [← Real.log_div (by positivity) hp.ne']
      calc
        _ ≤ t*((t+1)/t-1) := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (by positivity) hp)) hp.le
        _ = _ := by field_simp; ring
    rw [hi,sum_insert (by simp)]
    simp only [Nat.cast_add,Nat.cast_one]
    change D + _ ≤ _
    have split (n : ℕ) : Real.log (((N:ℝ)+1)+1)-Real.log n =
        (Real.log ((N:ℝ)+1)-Real.log n)+D := by dsimp [D]; ring
    simp_rw [split]
    rw [sum_add_distrib]
    simp only [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
    linarith only [ih,hD]

private theorem unweight {q : ℕ} (a : ZMod q) (N : ℕ) :
    |residue a N| *scale N ≤ |residueLog a N|+2*(N:ℝ) := by
  let f := fun n : ℕ => if (n : ZMod q)=a then (ArithmeticFunction.moebius n : ℝ) else 0
  have hs : 0 ≤ scale N := by unfold scale; linarith [Real.log_nonneg (by simp : (1:ℝ)≤(N:ℝ)+1)]
  have hlog : residueLog a N = ∑ n ∈ Ioc 0 N, f n*Real.log n := by
    unfold residueLog
    apply sum_congr rfl
    intro n _
    by_cases h : (n : ZMod q)=a <;> simp [h,f]
  have diff : residue a N*scale N-residueLog a N =
      ∑ n ∈ Ioc 0 N, f n*(scale N-Real.log n) := by
    rw [hlog]
    change (∑ n ∈ Ioc 0 N, f n)*scale N-_ = _
    simp only [sum_mul,mul_sub,sum_sub_distrib]
  have hcap : |residue a N*scale N-residueLog a N| ≤ 2*(N:ℝ) := by
    rw [diff]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ n ∈ Ioc 0 N, (1+(Real.log ((N:ℝ)+1)-Real.log n)) := by
        apply sum_le_sum
        intro n hn
        have H := mem_Ioc.mp hn
        have hn' : (0:ℝ)<n := by exact_mod_cast H.1
        have hN' : (n:ℝ) ≤ N := by exact_mod_cast H.2
        have hl := Real.log_le_log hn' (show (n:ℝ)≤(N:ℝ)+1 by linarith)
        have ha : |f n| ≤ 1 := by
          dsimp [f]
          split_ifs
          · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))
          · norm_num
        rw [abs_mul,abs_of_nonneg (show 0 ≤ scale N-Real.log n by unfold scale; linarith)]
        exact (mul_le_of_le_one_left (by unfold scale;linarith) ha).trans_eq (by unfold scale;ring)
      _ ≤ _ := by
        rw [sum_add_distrib]
        simp only [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,mul_one]
        linarith only [logLoss N]
  have tri := abs_sub_le (residue a N*scale N) (residueLog a N) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg hs] at tri
  linarith only [tri,hcap]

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

private theorem countBound {q : ℕ} (a : ZMod q) (N : ℕ) :
    ((range (N+1)).filter (fun n : ℕ => (n : ZMod q) = a)).card ≤ N / q + 1 := by
  let S := (range (N+1)).filter fun n : ℕ => (n : ZMod q) = a
  have h := card_le_card_of_injOn (s:=S) (t:=range (N/q+1)) (fun n => n/q) (by
    intro n hn
    have hn' := mem_range.mp (mem_filter.mp hn).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : n ≤ N)))) (by
    intro i hi j hj he
    have hij : (i : ZMod q) = (j : ZMod q) :=
      (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have hm : i % q = j % q := by simpa only [ZMod.val_natCast] using congrArg ZMod.val hij
    change i / q = j / q at he
    calc i = i % q + q * (i / q) := (Nat.mod_add_div i q).symm
         _ = j % q + q * (j / q) := by rw [hm,he]
         _ = j := Nat.mod_add_div j q)
  simpa only [card_range] using h

private theorem asRange {q : ℕ} (a : ZMod q) (N : ℕ) : residue a N =
    ∑ n ∈ range (N+1), if (n:ZMod q)=a then (ArithmeticFunction.moebius n:ℝ) else 0 := by
  unfold residue
  rw [show range (N+1)=insert 0 (Ioc 0 N) by ext n;simp,sum_insert (by simp)]
  simp

private theorem residueCountBound {q : ℕ} [NeZero q] (a : ZMod q) (N : ℕ) : |residue a N| ≤ (N:ℝ)/q+1 := by
  classical
  rw [asRange,← sum_filter]
  let S := (range (N+1)).filter (fun n : ℕ => (n:ZMod q)=a)
  calc
    _ ≤ ∑ n ∈ S, |(ArithmeticFunction.moebius n:ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ S, (1:ℝ) := sum_le_sum (fun n _ => by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n)))
    _ = (S.card:ℝ) := by simp
    _ ≤ ((N/q:ℕ):ℝ)+1 := by exact_mod_cast countBound a N
    _ ≤ _ := add_le_add Nat.cast_div_le le_rfl

private def classSet {q : ℕ} [NeZero q] (a : ZMod q) (g : ℕ) : Finset (ZMod q) :=
  univ.filter (fun b => IsUnit b ∧ (g:ZMod q)*b=a)

private theorem classCard {q : ℕ} [NeZero q] (a : ZMod q) (g : ℕ) (hg : 0<g) (hdiv : g ∣ q) :
    (classSet a g).card ≤ g := by
  classical
  let d := q/g
  have back : g*d=q := Nat.mul_div_cancel' hdiv
  have hd : 0<d := Nat.pos_of_ne_zero (by rintro (z : d=0);rw [z,mul_zero] at back;exact NeZero.ne q back.symm)
  have embed := card_le_card_of_injOn (s:=classSet a g) (t:=range g) (fun b : ZMod q => b.val/d)
    (fun b _ => mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [back];exact ZMod.val_lt b))) (by
      intro b hb c hc same
      have eb := (mem_filter.mp hb).2.2
      have ec := (mem_filter.mp hc).2.2
      have e : (g*b.val:ℕ) ≡ (g*c.val:ℕ) [MOD q] := (ZMod.natCast_eq_natCast_iff ..).mp
        (by simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using eb.trans ec.symm)
      have lift : g*b.val ≡ g*c.val [MOD g*d] := by rw [back]; exact e
      have he : b.val%d=c.val%d := Nat.ModEq.mul_left_cancel' hg.ne' lift
      apply ZMod.val_injective
      change b.val/d=c.val/d at same
      calc b.val = b.val%d+d*(b.val/d) := (Nat.mod_add_div ..).symm
           _ = c.val%d+d*(c.val/d) := by rw [he,same]
           _ = _ := Nat.mod_add_div ..)
  simpa only [card_range] using embed

private theorem decompose {q : ℕ} [NeZero q] (a : ZMod q) (N : ℕ) :
    let g := a.val.gcd q
    residue a N=(ArithmeticFunction.moebius g:ℝ)*∑ b ∈ classSet a g, residue b (N/g) := by
  classical
  let g := a.val.gcd q
  let F := fun n : ℕ => if (n:ZMod q)=a then (ArithmeticFunction.moebius n:ℝ) else 0
  have gg : g ∣ q := Nat.gcd_dvd_right .. 
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
  have gval {n : ℕ} (e : (n:ZMod q)=a) : n.gcd q=g := by
    have val : n%q=a.val := by simpa only [ZMod.val_natCast] using congrArg ZMod.val e
    exact (Nat.gcd_comm n q).trans ((Nat.gcd_rec q n).trans (by rw [val]))
  have restr : ∑ n ∈ range (N+1), F n = ∑ k ∈ range (N/g+1), F (g*k) := by
    rw [← sumMultiples g N gp F,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : g ∣ n
    · rw [if_pos h]
    · have no : (n:ZMod q)≠a := fun e => h (gval e ▸ Nat.gcd_dvd_left n q)
      simp [F,h,no]
  have row (k : ℕ) : F (g*k) = (ArithmeticFunction.moebius g:ℝ)*
      (if (k:ZMod q) ∈ classSet a g then (ArithmeticFunction.moebius k:ℝ) else 0) := by
    dsimp only [F]
    by_cases h : ((g*k:ℕ):ZMod q)=a
    · rw [if_pos h]
      have hprod : (g:ZMod q)*(k:ZMod q)=a := by simpa only [Nat.cast_mul] using h
      by_cases unit : IsUnit (k:ZMod q)
      · have mem : (k:ZMod q) ∈ classSet a g := mem_filter.mpr ⟨mem_univ _,unit,hprod⟩
        have cop := ((ZMod.isUnit_iff_coprime k q).mp unit).coprime_dvd_right gg
        rw [if_pos mem,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime cop.symm,Int.cast_mul]
      · have no : (k:ZMod q) ∉ classSet a g := fun mem => unit (mem_filter.mp mem).2.1
        have ns : ¬Squarefree (g*k) := by
          intro hs
          have hk := Nat.coprime_div_gcd_of_squarefree hs (NeZero.ne q)
          rw [gval h,Nat.mul_div_cancel_left k gp] at hk
          exact unit ((ZMod.isUnit_iff_coprime k q).mpr hk)
        rw [if_neg no,ArithmeticFunction.moebius_eq_zero_of_not_squarefree ns,Int.cast_zero,mul_zero]
    · have no : (k:ZMod q) ∉ classSet a g := fun mem => h (by simpa only [Nat.cast_mul] using (mem_filter.mp mem).2.2)
      rw [if_neg h,if_neg no,mul_zero]
  change residue a N=(ArithmeticFunction.moebius g:ℝ)*∑ b ∈ classSet a g, residue b (N/g)
  rw [asRange]
  change (∑ n ∈ range (N+1), F n)=_
  rw [restr]
  simp_rw [row]
  rw [← mul_sum]
  congr 1
  simp_rw [asRange]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp

private theorem extend (C : ℝ) (hC : 0≤C)
    (saved : ∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (N : ℕ), |residue (a:ZMod q) N| *scale N ≤ C*N)
    (q : ℕ) [NeZero q] (a : ZMod q) (N : ℕ) : |residue a N| *scale N ≤ (2*C+4)*(N:ℝ) + 2 := by
  classical
  have logs (m : ℕ) : 1≤scale m := by unfold scale;linarith [Real.log_nonneg (by simp : (1:ℝ)≤(m:ℝ)+1)]
  have cmp (y : ℕ) (h : N+1 ≤ (y+1)^2) : scale N ≤ 2*scale y := by
    have hc : (N:ℝ)+1 ≤ ((y:ℝ)+1)^2 := by exact_mod_cast h
    have l := Real.log_le_log (by positivity) hc
    rw [Real.log_pow,Nat.cast_ofNat] at l
    unfold scale
    linarith
  let g := a.val.gcd q
  have hd : g ∣ q := Nat.gcd_dvd_right ..
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
  by_cases large : N.sqrt < q
  · have sc : scale N ≤ 2*((N.sqrt:ℝ)+1) := (cmp N.sqrt (Nat.succ_le_of_lt (Nat.lt_succ_sqrt' N))).trans
      (mul_le_mul_of_nonneg_left (by unfold scale;linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<(N.sqrt:ℝ)+1)]) (by norm_num))
    have qu : (N.sqrt:ℝ)+1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt large
    have pr : ((N:ℝ)/q)*((N.sqrt:ℝ)+1) ≤ N := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (by exact_mod_cast NeZero.pos q : (0:ℝ)<q)).mpr (mul_le_mul_of_nonneg_left qu (Nat.cast_nonneg _))
    have root : (N.sqrt:ℝ) ≤ N := by exact_mod_cast Nat.sqrt_le_self N
    have b := mul_le_mul (residueCountBound a N) sc (zero_le_one.trans (logs N)) (by positivity : 0≤(N:ℝ)/q+1)
    linarith only [b,pr,root,mul_nonneg hC (Nat.cast_nonneg (α:=ℝ) N)]
  · let y := N/g
    have gs : g ≤ N.sqrt := (Nat.le_of_dvd (NeZero.pos q) hd).trans (le_of_not_gt large)
    have gy : g≤y := (Nat.le_div_iff_mul_le gp).mpr ((Nat.mul_le_mul gs gs).trans (Nat.sqrt_le N))
    have hi := (Nat.div_lt_iff_lt_mul gp).mp (Nat.lt_succ_self (N/g))
    have bound : N+1 ≤ (y+1)^2 := (Nat.succ_le_of_lt hi).trans (by rw [pow_two];exact Nat.mul_le_mul_left _ (Nat.le_succ_of_le gy))
    have terms : (∑ b ∈ classSet a g, |residue b y|)*scale y ≤ (g:ℝ)*(C*(y:ℝ)) := by
      rw [sum_mul]
      calc
        _ ≤ ∑ _b ∈ classSet a g, C*(y:ℝ) := sum_le_sum (fun b hb => by
          have hu : IsUnit b := (mem_filter.mp hb).2.1
          simpa only [hu.unit_spec] using saved q hu.unit y)
        _ = ((classSet a g).card:ℝ)*(C*(y:ℝ)) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast classCard a g gp hd) (by positivity)
    have ab : |residue a N| ≤ ∑ b ∈ classSet a g, |residue b y| := by
      have split := decompose a N
      change residue a N=(ArithmeticFunction.moebius g:ℝ)*∑ b ∈ classSet a g, residue b y at split
      rw [split,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=g))).trans
        (abs_sum_le_sum_abs _ _)
    have yd : (g:ℝ)*(y:ℝ) ≤ N := by exact_mod_cast (by rw [mul_comm];exact Nat.div_mul_le_self N g : g*y ≤ N)
    have h := mul_le_mul ab (cmp y bound) (zero_le_one.trans (logs N)) (sum_nonneg (fun _ _ => abs_nonneg _))
    nlinarith only [h,terms,mul_le_mul_of_nonneg_left yd hC,Nat.cast_nonneg (α:=ℝ) N]

theorem solution : ∃ C : ℝ, 0≤C ∧
    (∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (N : ℕ), |residueLog (a:ZMod q) N| ≤ C*(N:ℝ)) ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q) (N : ℕ), |residue a N| * scale N ≤ C*(N:ℝ)) := by
  obtain ⟨K,hK,hs⟩ := GRH.all_moduli_siegel_walfisz_logarithmic_envelopes_and_divisor_quotients.2
  let D := K+3
  have hD : 0≤D := by dsimp [D]; linarith
  have reduced (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (N : ℕ) : |residueLog (a:ZMod q) N| ≤ D*N ∧ |residue (a:ZMod q) N| *scale N ≤ D*N := by
    have e := weightedBound a N
    have p := hs q N (divided a)
    have u := unweight (a:ZMod q) N
    dsimp [D]
    constructor <;> linarith only [e,p,u,Nat.cast_nonneg (α:=ℝ) N]
  refine ⟨2*D+6,by positivity,?_,?_⟩
  · intro q _ a N
    exact (reduced q a N).1.trans (mul_le_mul_of_nonneg_right (by linarith : D≤2*D+6) (Nat.cast_nonneg _))
  · intro q _ a N
    by_cases h : N=0
    · subst N; simp [residue]
    have h1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have e := extend D hD (fun t _ b n => (reduced t b n).2) q a N
    linarith only [e,h1]
