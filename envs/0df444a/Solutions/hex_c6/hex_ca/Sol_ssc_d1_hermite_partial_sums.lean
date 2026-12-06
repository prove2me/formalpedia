-- Prove2me | solution 1 for ssc_d1_hermite_partial_sums
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:04.072284+00:00
-- url     : https://prove2.me/submissions/66a595f1-d9fa-4cac-a855-dd0a65c7dfc7

import Definitions.hex_b0.hex_c7.Def_SscRecoveryTerms
import Theorems.hex_cd.hex_88.Thm_ssc_d1_hermite_scalar_weights
import Theorems.hex_4f.hex_a9.Thm_ssc_d1_hermite_jet_height
namespace PartialSumProof
open Ssc.D1 Ssc.D1.RationalJet

private theorem nonnegative (xs : List ℚ) : 0≤mass xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact add_nonneg (abs_nonneg _) ih

private theorem entry {D : ℕ} (xs : List ℚ) (i : ℕ) (shared : common D xs) :
    (xs[i]?.getD 0).den∣D ∧ |xs[i]?.getD 0|≤mass xs := by
  induction xs generalizing i with
  | nil => simp [mass]
  | cons x xs ih =>
    have tail : common D xs := fun q hq => shared q (List.mem_cons_of_mem _ hq)
    cases i with
    | zero => exact ⟨shared x (by simp),le_add_of_nonneg_right (nonnegative _)⟩
    | succ i =>
      obtain ⟨hd,hm⟩ := ih i tail
      exact ⟨hd,hm.trans (le_add_of_nonneg_left (abs_nonneg x))⟩

private theorem sum {ι : Type} [DecidableEq ι] (A : Finset ι) {D : ℕ} {B : ℚ} (f : ι→ℚ)
    (hx : ∀ i ∈ A, (f i).den∣D ∧ |f i|≤B) :
    (A.sum f).den∣D ∧ |A.sum f|≤(A.card:ℚ)*B := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A fresh ih =>
    obtain ⟨d,v⟩ := hx i (Finset.mem_insert_self ..)
    obtain ⟨ds,vs⟩ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert fresh,Finset.card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ⟨(Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd d ds),(abs_add_le _ _).trans (by linarith)⟩

end PartialSumProof

theorem solution {a : ℕ} (b : Ssc.D1.Grid a) (u M p : ℕ)
    (data : ∀ t : Ssc.D1.Grid a, ℕ → ZMod (2^Ssc.D1.nodePrecision u M p t)) :
    let h := (3*M+u-1)/u
    let K := h*u
    let N := 2^(a+1)
    let L := N*K
    let V := p+8*h*2^a+8*M*(a+1)
    let J := L+L*K+K
    let B := ((N:ℚ)^L)*((K:ℚ)*(2:ℚ)^V*(2+((N:ℚ)+1)^L)^K)
    ∀ A : Finset (Ssc.D1.Grid a × Fin K),
      let value := A.sum (fun x => Ssc.D1.RationalJet.gridTerm b u M p data x.1 x.2.val)
      value.den∣N.factorial^J ∧ |value|≤(A.card:ℚ)*B := by
  let h := (3*M+u-1)/u
  let K := h*u
  let N := 2^(a+1)
  let L := N*K
  let V := p+8*h*2^a+8*M*(a+1)
  let D := N.factorial
  let H := ((N:ℚ)+1)^L
  let J := L+L*K+K
  let B := ((N:ℚ)^L)*((K:ℚ)*(2:ℚ)^V*(2+H)^K)
  let term := fun x : Ssc.D1.Grid a × Fin K => Ssc.D1.RationalJet.gridTerm b u M p data x.1 x.2.val
  change ∀ A : Finset (Ssc.D1.Grid a × Fin K), (A.sum term).den∣D^J ∧ |A.sum term|≤(A.card:ℚ)*B
  intro A
  apply PartialSumProof.sum A term
  rintro ⟨t,i⟩ _
  let v := Ssc.D1.nodePrecision u M p t
  let m := h*(u-Ssc.D1.gridLevel t)
  let rep := Ssc.D1.centeredGridRep b
  let jet := Ssc.D1.RationalJet.quotientJet rep u h t (data t)
  let c := jet[i.val]?.getD 0
  let w := Ssc.D1.gridWeight rep u h t
  let z := -(rep t:ℚ)/(2:ℚ)^(a+1)
  have mk : m≤K := Nat.mul_le_mul_left h (Nat.sub_le ..)
  have vp : v≤V := by
    unfold v V Ssc.D1.nodePrecision
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (8*h)
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))) p) _
  obtain ⟨_,_,dd,mm⟩ := ssc_d1_hermite_jet_height b t u h (data t)
  obtain ⟨cd,cm⟩ := PartialSumProof.entry (D:=(D^L)^m) jet i.val dd
  change c.den∣(D^L)^m at cd
  change |c|≤Ssc.D1.RationalJet.mass jet at cm
  rw [←pow_mul] at cd
  have cDen := cd.trans (pow_dvd_pow D (Nat.mul_le_mul_left L mk))
  have high : 1≤2+H := by
    have hh : 0≤H := by dsimp [H]; positivity
    linarith
  have largeC : |c|≤(K:ℚ)*(2:ℚ)^V*(2+H)^K := by
    apply (cm.trans mm).trans
    gcongr <;> norm_num
  obtain ⟨wd,wm,zd,zm⟩ := ssc_d1_hermite_scalar_weights b t u h i.val
  change w.den∣D^L at wd
  have zDen : (z^i.val).den∣D^K := zd.trans (pow_dvd_pow D i.isLt.le)
  change (w*c*z^i.val).den∣D^J ∧ |w*c*z^i.val|≤B
  refine ⟨?_,?_⟩
  · have prod := (Rat.mul_den_dvd w c).trans (Nat.mul_dvd_mul wd cDen)
    have final := (Rat.mul_den_dvd (w*c) (z^i.val)).trans (Nat.mul_dvd_mul prod zDen)
    simpa only [J,pow_add] using final
  · rw [abs_mul,abs_mul]
    have pair := mul_le_mul wm largeC (abs_nonneg c) (by positivity)
    exact (mul_le_mul_of_nonneg_left zm (mul_nonneg (abs_nonneg w) (abs_nonneg c))).trans (by simpa only [mul_one] using pair)
