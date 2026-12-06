-- Prove2me | solution 1 for ssc_d1_hermite_scalar_weights
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:42.703045+00:00
-- url     : https://prove2.me/submissions/e5baf2cb-985c-4c2b-9ceb-5b207f40f96e

import Theorems.hex_7a.hex_03.Thm_ssc_d1_grid_fraction
import Mathlib.Data.Int.Lemmas
namespace ScalarWeightProof
open Ssc.D1

private theorem power {z : ℚ} {D : ℕ} (hz : z.den∣D) (i : ℕ) : (z^i).den∣D^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_succ]
    exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul ih hz)

private theorem repSize {a : ℕ} (b q : Grid a) : (centeredGridRep b q).natAbs≤2^(a+1) :=
  Int.natAbs_coe_sub_coe_le_of_le (b+q).val_lt.le b.val_lt.le

end ScalarWeightProof

theorem solution {a : ℕ} (b t : Ssc.D1.Grid a) (u h i : ℕ) :
    let N := 2^(a+1)
    let L := N*(h*u)
    let rep := Ssc.D1.centeredGridRep b
    let w := Ssc.D1.gridWeight rep u h t
    let z := -(rep t:ℚ)/(2:ℚ)^(a+1)
    w.den∣N.factorial^L ∧ |w|≤(N:ℚ)^L ∧ (z^i).den∣N.factorial^i ∧ |z^i|≤1 := by
  let N := 2^(a+1)
  let K := h*u
  let rep := Ssc.D1.centeredGridRep b
  let D := N.factorial
  let nodes := (Finset.univ.erase (0:Ssc.D1.Grid a)).erase t
  let f := fun q : Ssc.D1.Grid a => -(rep q:ℚ)/((rep t:ℚ)-rep q)
  let w := fun q : Ssc.D1.Grid a => (f q)^(h*(u-Ssc.D1.gridLevel q))
  have unit : (1:ℚ)≤N := by exact_mod_cast (Nat.one_le_two_pow (n:=a+1))
  have factor (q : Ssc.D1.Grid a) : (f q).den∣D ∧ |f q|≤N := by
    have diff : rep t-rep q=((b+t).val:ℤ)-(b+q).val := by dsimp [rep,Ssc.D1.centeredGridRep]; ring
    have fit : (rep t-rep q).natAbs≤N := diff ▸ Int.natAbs_coe_sub_coe_le_of_le (b+t).val_lt.le (b+q).val_lt.le
    have top : (-rep q).natAbs≤N := by simpa only [Int.natAbs_neg] using ScalarWeightProof.repSize b q
    simpa only [Int.cast_neg,Int.cast_sub] using ssc_d1_grid_fraction N (-rep q) (rep t-rep q) top fit
  have bounded (A : Finset (Ssc.D1.Grid a)) :
      (A.prod w).den∣D^(A.card*K) ∧ |A.prod w|≤(N:ℚ)^(A.card*K) := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert q A fresh ih =>
      let j := h*(u-Ssc.D1.gridLevel q)
      have leK : j≤K := Nat.mul_le_mul_left h (Nat.sub_le ..)
      rw [Finset.prod_insert fresh,Finset.card_insert_of_notMem fresh,Nat.succ_mul]
      have fq := factor q
      have fd : (w q).den∣D^K := (ScalarWeightProof.power fq.1 j).trans (pow_dvd_pow D leK)
      have fm : |w q|≤(N:ℚ)^K := by
        change |(f q)^j|≤(N:ℚ)^K
        rw [abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) fq.2 j).trans (pow_le_pow_right₀ unit leK)
      rw [pow_add,pow_add,abs_mul]
      refine ⟨(Rat.mul_den_dvd _ _).trans ?_,?_⟩
      · simpa only [mul_comm] using Nat.mul_dvd_mul fd ih.1
      · simpa only [mul_comm] using mul_le_mul fm ih.2 (abs_nonneg _) (pow_nonneg (zero_le_one.trans unit) _)
  have limit : nodes.card≤N := by
    apply (Finset.card_le_univ nodes).trans_eq
    exact ZMod.card _
  obtain ⟨wd,wm⟩ := bounded nodes
  have gr := Nat.mul_le_mul_right K limit
  let z := -(rep t:ℚ)/(2:ℚ)^(a+1)
  have fact := ssc_d1_grid_fraction N (-rep t) (N:ℤ)
    (by simpa only [Int.natAbs_neg] using ScalarWeightProof.repSize b t) (by simp)
  have castN : (N:ℚ)=(2:ℚ)^(a+1) := by dsimp [N]; norm_cast
  have converted : z=((-rep t:ℤ):ℚ)/((N:ℤ):ℚ) := by rw [Int.cast_neg,Int.cast_natCast,castN]
  have zd : z.den∣D := converted ▸ fact.1
  have topBound : |(rep t:ℚ)|≤(N:ℚ) := by
    have uu : |rep t|≤(N:ℤ) := by
      rw [←Int.natCast_natAbs]
      exact_mod_cast ScalarWeightProof.repSize b t
    exact_mod_cast uu
  have zm : |z|≤1 := by
    change |-(rep t:ℚ)/(2:ℚ)^(a+1)|≤1
    rw [←castN]
    rw [abs_div,abs_neg,abs_of_nonneg (zero_le_one.trans unit),div_le_one (zero_lt_one.trans_le unit)]
    exact topBound
  exact ⟨wd.trans (pow_dvd_pow D gr),wm.trans (pow_le_pow_right₀ unit gr),ScalarWeightProof.power zd i,
    by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) zm⟩
