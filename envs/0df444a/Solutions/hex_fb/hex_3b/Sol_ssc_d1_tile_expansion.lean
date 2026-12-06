-- Prove2me | solution 1 for ssc_d1_tile_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:35.633258+00:00
-- url     : https://prove2.me/submissions/d2236fb2-71f5-49c9-8191-6b301cee2d29

import Definitions.hex_30.hex_2c.Def_SscCrossing
import Theorems.hex_5a.hex_63.Thm_ssc_d1_geometric_remainder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
private theorem oddUnit {R : Type*} [CommRing R] (p : ℕ) (h : (2:R)^(p+1)=0)
    (d : ℤ) (odd : Odd d) (w : R) : IsUnit ((d:R)+2*w) := by
  obtain ⟨k,rfl⟩ := odd
  have nil : IsNilpotent ((2:R)*((k:R)+w)) := ⟨p+1,by rw [mul_pow,h,zero_mul]⟩
  convert nil.isUnit_one_add using 1
  push_cast
  ring

theorem solution {R : Type} [CommRing R] (p a i v : ℕ) (va : v ≤ a) (vi : v ≤ i)
    (d : ℤ) (odd : Odd d) (z diagonal j entry : R) (precision : (2:R)^(p+1)=0)
    (normalized : ((d:R) + 2^(a+1-v)*z - 2^(i+1-v)*j)*entry =
      2^(a+1-v)*z*diagonal) :
    entry = (Finset.range p).sum (fun b => Ssc.D1.tileCoefficient a i v d z diagonal b * j^b) ∧
    ∀ b, (2:R)^(b+1) ∣ Ssc.D1.tileCoefficient a i v d z diagonal b := by
  let A := (2:R)^(a+1-v)
  let B := (2:R)^(i+1-v)
  let D := (d:R)+A*z
  let U := Ring.inverse D
  let first := A*z*diagonal*U
  let ratio := B*U
  have fa : A=2*2^(a-v) := by dsimp [A]; rw [show a+1-v=(a-v)+1 by omega,pow_succ]; ring
  have fb : B=2*2^(i-v) := by dsimp [B]; rw [show i+1-v=(i-v)+1 by omega,pow_succ]; ring
  have unitD : IsUnit D := by
    change IsUnit ((d:R)+A*z)
    rw [fa,mul_assoc]
    exact oddUnit p precision d odd _
  have uD : U*D=1 := Ring.inverse_mul_cancel D unitD
  have ha : (2:R)∣first := by
    refine ⟨2^(a-v)*z*diagonal*U,?_⟩
    dsimp only [first]; rw [fa]; ring
  have hb : (2:R)∣ratio := by
    refine ⟨2^(i-v)*U,?_⟩
    dsimp only [ratio]; rw [fb]; ring
  have hb' : (2:R)∣ratio*j := dvd_mul_of_dvd_left hb _
  have nil : IsNilpotent (ratio*j) := by
    obtain ⟨b,eq⟩ := hb'
    exact ⟨p+1,by rw [eq,mul_pow,precision,zero_mul]⟩
  have entryEq : (1-ratio*j)*entry=first := by
    calc
      _ = U*((D-B*j)*entry) := by dsimp only [ratio]; linear_combination -(entry)*uD
      _ = _ := by rw [show (D-B*j)*entry=A*z*diagonal from normalized]; dsimp only [first]; ring
  change entry = (Finset.range p).sum (fun b => first*ratio^b*j^b) ∧ _
  constructor
  · apply nil.isUnit_one_sub.mul_left_cancel
    rw [entryEq]
    have geom := ssc_d1_geometric_remainder p first (ratio*j) precision ha hb'
    simpa only [mul_pow,←mul_assoc] using geom.symm
  · intro b
    obtain ⟨u,hu⟩ := ha
    obtain ⟨w,hw⟩ := hb
    change (2:R)^(b+1)∣first*ratio^b
    refine ⟨u*w^b,?_⟩
    rw [hu,hw,mul_pow,pow_succ]
    ring
