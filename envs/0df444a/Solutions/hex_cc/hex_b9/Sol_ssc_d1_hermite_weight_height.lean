-- Prove2me | solution 1 for ssc_d1_hermite_weight_height
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:45.508769+00:00
-- url     : https://prove2.me/submissions/c92f5d82-00d9-4b67-bf1e-c4b2c5d88491

import Theorems.hex_d6.hex_6c.Thm_ssc_d1_fraction_operations
import Theorems.hex_7a.hex_03.Thm_ssc_d1_grid_fraction
import Mathlib.Data.Int.Lemmas
namespace WeightHeightProof
open Ssc.D1 Ssc.D1.RationalJet

private theorem scaleUp {D E : ℕ} {xs : List ℚ} (hx : common D xs) (h : D ∣ E) : common E xs :=
  fun q mem => (hx q mem).trans h

private theorem grow {D i j : ℕ} {H : ℚ} {xs : List ℚ} (hH : 1≤H) (hij : i≤j)
    (hx : common (D^i) xs ∧ mass xs≤H^i) : common (D^j) xs ∧ mass xs≤H^j :=
  ⟨scaleUp hx.1 (pow_dvd_pow D hij),hx.2.trans (pow_le_pow_right₀ hH hij)⟩

private theorem product {D l m : ℕ} {H : ℚ} {x y : List ℚ} (hH : 0≤H)
    (hx : common (D^l) x ∧ mass x≤H^l) (hy : common (D^m) y ∧ mass y≤H^m) :
    common (D^(l+m)) (mul x y) ∧ mass (mul x y)≤H^(l+m) := by
  rw [pow_add,pow_add]
  have ops := ssc_d1_fraction_operations x y (D^l) (D^m)
  have nonnegative (zs : List ℚ) : 0≤mass zs := by
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      change 0≤|z|+mass zs
      exact add_nonneg (abs_nonneg _) ih
  exact ⟨ops.2.1 hx.1 hy.1,ops.2.2.2.trans (mul_le_mul hx.2 hy.2 (nonnegative y) (pow_nonneg hH _))⟩

private theorem linear {D m : ℕ} {N z : ℚ} (hz : z.den∣D) (hb : |z|≤N) (hN : 0≤N) :
    common (D^m) (RationalJet.ops.power [1] [1,z] m) ∧ mass (RationalJet.ops.power [1] [1,z] m)≤(N+1)^m := by
  induction m with
  | zero => simp [RingCode.power,common,mass]
  | succ m ih =>
    have lin : common (D^1) [1,z] ∧ mass [1,z]≤(N+1)^1 := by
      refine ⟨by simpa [common] using hz,?_⟩
      simp only [mass,abs_one,add_zero,pow_one]
      linarith
    exact product (by linarith) ih lin

private theorem ratio (N : ℕ) (v : ℤ) (bound : v.natAbs≤N) :
    (((N:ℚ)/(v:ℚ)).den∣N.factorial) ∧ |(N:ℚ)/(v:ℚ)|≤N := by
  simpa only [Int.cast_natCast] using ssc_d1_grid_fraction N (N:ℤ) v (by simp) bound

end WeightHeightProof

theorem solution {a : ℕ} (b t : Ssc.D1.Grid a) (u h : ℕ) :
    let N := 2^(a+1)
    let L := N*(h*u)
    let E := Ssc.D1.RationalJet.localWeight (Ssc.D1.centeredGridRep b) u h t
    Ssc.D1.RationalJet.common (N.factorial^L) E ∧
      Ssc.D1.RationalJet.mass E ≤ ((N:ℚ)+1)^L := by
  let N := 2^(a+1)
  let rep := Ssc.D1.centeredGridRep b
  let D := N.factorial
  let H := (N:ℚ)+1
  let m := h*u
  have high : 1≤H := by dsimp [H]; linarith [Nat.cast_nonneg (α:=ℚ) N]
  let step := fun (j : ℕ) (xs : List ℚ) =>
    let q := (j:Ssc.D1.Grid a)
    if q=0 ∨ q=t then xs else
      Ssc.D1.RationalJet.mul (Ssc.D1.RationalJet.ops.power [1] [1,(2:ℚ)^(a+1)/((rep t:ℚ)-rep q)]
        (h*(u-Ssc.D1.gridLevel q))) xs
  have fold (js : List ℕ) :
      Ssc.D1.RationalJet.common (D^(js.length*m)) (js.foldr step [1]) ∧
      Ssc.D1.RationalJet.mass (js.foldr step [1])≤H^(js.length*m) := by
    induction js with
    | nil => simp [Ssc.D1.RationalJet.common,Ssc.D1.RationalJet.mass]
    | cons j js ih =>
      let q := (j:Ssc.D1.Grid a)
      let z := (2:ℚ)^(a+1)/((rep t:ℚ)-rep q)
      let ord := h*(u-Ssc.D1.gridLevel q)
      rw [List.length_cons,Nat.succ_mul,List.foldr_cons]
      by_cases skip : q=0 ∨ q=t
      · rw [show step j _=js.foldr step [1] from if_pos skip]
        exact WeightHeightProof.grow high (Nat.le_add_right ..) ih
      · rw [show step j _=Ssc.D1.RationalJet.mul (Ssc.D1.RationalJet.ops.power [1] [1,z] ord) (js.foldr step [1]) from if_neg skip]
        have diff : rep t-rep q=((b+t).val:ℤ)-(b+q).val := by dsimp [rep,Ssc.D1.centeredGridRep]; ring
        have fit : (rep t-rep q).natAbs≤N := diff ▸ Int.natAbs_coe_sub_coe_le_of_le (b+t).val_lt.le (b+q).val_lt.le
        have value : z=(N:ℚ)/((rep t-rep q:ℤ):ℚ) := by simp [z,N]
        obtain ⟨den,amp⟩ := WeightHeightProof.ratio N _ fit
        rw [←value] at den amp
        have base := WeightHeightProof.linear (m:=ord) den amp (Nat.cast_nonneg N)
        have ordle : ord≤m := Nat.mul_le_mul_left _ (Nat.sub_le ..)
        exact WeightHeightProof.grow high (by omega) (WeightHeightProof.product (zero_le_one.trans high) base ih)
  have all := fold (List.range N)
  simp only [List.length_range] at all
  exact all
