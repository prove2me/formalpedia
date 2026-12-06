-- Prove2me | solution 1 for ssc_d1_fraction_operations
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:17.995899+00:00
-- url     : https://prove2.me/submissions/b479f98b-b803-4184-bffd-3ada6df0818e

import Definitions.hex_0f.hex_bd.Def_SscFractionSize
namespace FractionOperationsProof
open Ssc.D1 Ssc.D1.RationalJet

private theorem cons {x : ℚ} {xs : List ℚ} {D : ℕ} : common D (x::xs) ↔ x.den∣D ∧ common D xs := by
  simp [common]

private theorem addDen {D : ℕ} (xs ys : List ℚ) (hx : common D xs) (hy : common D ys) : common D (add xs ys) := by
  induction xs generalizing ys with
  | nil => exact hy
  | cons x xs ih =>
    cases ys with
    | nil => exact hx
    | cons y ys =>
      have fx := cons.mp hx
      have fy := cons.mp hy
      exact cons.mpr ⟨(Rat.add_den_dvd_lcm x y).trans (Nat.lcm_dvd fx.1 fy.1),ih ys fx.2 fy.2⟩

private theorem mulDen {D E : ℕ} (xs ys : List ℚ) (hx : common D xs) (hy : common E ys) : common (D*E) (mul xs ys) := by
  induction xs with
  | nil => simp [mul,common]
  | cons x xs ih =>
    have fx := cons.mp hx
    apply addDen
    · intro q hq
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
      exact (Rat.mul_den_dvd x v).trans (Nat.mul_dvd_mul fx.1 (hy v hv))
    · exact cons.mpr ⟨by simp,ih fx.2⟩

private theorem nonnegative (xs : List ℚ) : 0≤mass xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact add_nonneg (abs_nonneg _) ih

private theorem addMass (xs ys : List ℚ) : mass (add xs ys)≤mass xs+mass ys := by
  induction xs generalizing ys with
  | nil => simp [add,RingCode.addCoefficients,mass]
  | cons x xs ih =>
    cases ys with
    | nil => simp [add,RingCode.addCoefficients,mass]
    | cons y ys =>
      change |x+y|+mass (add xs ys)≤(|x|+mass xs)+(|y|+mass ys)
      linarith [abs_add_le x y,ih ys]

private theorem scaleMass (c : ℚ) (xs : List ℚ) : mass (xs.map (c*·))=|c| * mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp only [List.map_cons,mass,abs_mul,ih,mul_add]

private theorem mulMass (xs ys : List ℚ) : mass (mul xs ys)≤mass xs*mass ys := by
  induction xs with
  | nil => simp [mul,mass]
  | cons x xs ih =>
    rw [mul]
    apply (addMass _ _).trans
    simp only [scaleMass,mass,abs_zero,zero_add,add_mul]
    linarith

end FractionOperationsProof

theorem solution (x y : List ℚ) (D E : ℕ) :
    (Ssc.D1.RationalJet.common D x → Ssc.D1.RationalJet.common D y →
      Ssc.D1.RationalJet.common D (Ssc.D1.RationalJet.add x y)) ∧
    (Ssc.D1.RationalJet.common D x → Ssc.D1.RationalJet.common E y →
      Ssc.D1.RationalJet.common (D*E) (Ssc.D1.RationalJet.mul x y)) ∧
    Ssc.D1.RationalJet.mass (Ssc.D1.RationalJet.add x y)≤Ssc.D1.RationalJet.mass x+Ssc.D1.RationalJet.mass y ∧
    Ssc.D1.RationalJet.mass (Ssc.D1.RationalJet.mul x y)≤Ssc.D1.RationalJet.mass x*Ssc.D1.RationalJet.mass y := by
  exact ⟨FractionOperationsProof.addDen x y,FractionOperationsProof.mulDen x y,
    FractionOperationsProof.addMass x y,FractionOperationsProof.mulMass x y⟩
