-- Prove2me | solution 1 for FourCubes.Recovery.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-11T19:32:00.772934+00:00
-- url     : https://prove2.me/submissions/3a5eb512-e89d-4be6-9edf-5715363635a6

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_14.hex_af.Def_FourCubes_Forward
import Definitions.hex_3f.hex_47.Def_FourCubes_CommonFactor
import Definitions.hex_4e.hex_53.Def_FourCubes_EisensteinNorm
import Theorems.hex_f2.hex_75.Thm_FourCubes_Recovery_cubic_content
import Theorems.hex_bf.hex_56.Thm_FourCubes_Eisenstein_exists_norm_direction

set_option autoImplicit false


/-!
# The exact content of the auxiliary cubic

Here "content" means the positive gcd of the coordinates at an integer point.
The identities and gcd computations are in the ordinary integers.
-/

namespace FourCubes





private theorem igcd_nonneg (a b : ℤ) : 0 ≤ igcd a b := Int.natCast_nonneg _

private theorem igcd_left (a b : ℤ) : igcd a b ∣ a := Int.gcd_dvd_left a b

private theorem igcd_right (a b : ℤ) : igcd a b ∣ b := Int.gcd_dvd_right a b

private theorem dvd_igcd {d a b : ℤ} (ha : d ∣ a) (hb : d ∣ b) : d ∣ igcd a b :=
  Int.dvd_coe_gcd ha hb

private theorem dvd_igcd_iff {d a b : ℤ} : d ∣ igcd a b ↔ d ∣ a ∧ d ∣ b :=
  ⟨fun h => ⟨h.trans (igcd_left a b), h.trans (igcd_right a b)⟩,
    fun h => dvd_igcd h.1 h.2⟩

private theorem dvd_igcd3_iff {d a b c : ℤ} : d ∣ igcd3 a b c ↔ d ∣ a ∧ d ∣ b ∧ d ∣ c := by
  simp only [igcd3, dvd_igcd_iff]

private theorem igcd_pos_of_right_ne_zero {a b : ℤ} (hb : b ≠ 0) : 0 < igcd a b := by
  have hn : Int.gcd a b ≠ 0 := fun h => hb (Int.gcd_eq_zero_iff.mp h).2
  unfold igcd
  exact_mod_cast Nat.pos_of_ne_zero hn














namespace Quadruple











end Quadruple

namespace Recovery























private theorem p_pos {v : Triple ℤ} (hh : 0 < height v) : 0 < p v := by
  unfold height at hh
  have hne : v.a - v.b ≠ 0 := by omega
  have hsq : 0 < (v.a - v.b) ^ 2 := sq_pos_of_ne_zero hne
  have heq : 4 * p v = (v.a-v.b)^2+3*(v.a+v.b)^2 := by
    unfold p Eisenstein.norm
    ring
  have h4 : 0 < 4 * p v := heq.symm ▸
    add_pos_of_pos_of_nonneg hsq (mul_nonneg (by decide) (sq_nonneg _))
  omega















end Recovery
end FourCubes


namespace FourCubes
namespace Recovery

private theorem crt_pair {d e : ℤ} (h : IsCoprime d e) (a b : ℤ) :
    ∃ t : ℤ, d ∣ t-a ∧ e ∣ t-b := by
  obtain ⟨u,v,huv⟩ := h
  let t := a+u*d*(b-a)
  refine ⟨t, ⟨u*(b-a), ?_⟩, ⟨-v*(b-a), ?_⟩⟩
  · dsimp [t]
    ring
  · dsimp [t]
    linear_combination (b-a)*huv

private theorem crt_three {d1 d2 d3 : ℤ}
    (h12 : IsCoprime d1 d2) (h13 : IsCoprime d1 d3) (h23 : IsCoprime d2 d3)
    (a1 a2 a3 : ℤ) : ∃ t : ℤ, d1 ∣ t-a1 ∧ d2 ∣ t-a2 ∧ d3 ∣ t-a3 := by
  obtain ⟨u,hu1,hu2⟩ := crt_pair h12 a1 a2
  obtain ⟨t,ht,ht3⟩ := crt_pair (h13.mul_left h23) u a3
  have h1 := (dvd_mul_right d1 d2).trans ht
  have h2 := (dvd_mul_left d2 d1).trans ht
  refine ⟨t,?_,?_,ht3⟩
  · obtain ⟨portDvdWitness, portDvdEq⟩ := dvd_add h1 hu1
    refine ⟨portDvdWitness, ?_⟩
    rw [← portDvdEq] <;> ring
  · obtain ⟨portDvdWitness, portDvdEq⟩ := dvd_add h2 hu2
    refine ⟨portDvdWitness, ?_⟩
    rw [← portDvdEq] <;> ring

private theorem crt_weighted {d1 d2 d3 : ℤ}
    (h12 : IsCoprime d1 d2) (h13 : IsCoprime d1 d3) (h23 : IsCoprime d2 d3)
    (c1 c2 c3 : ℤ) :
    ∃ t : ℤ, d1 ∣ t*(d2*d3)-c1 ∧ d2 ∣ t*(d1*d3)-c2 ∧ d3 ∣ t*(d1*d2)-c3 := by
  obtain ⟨a1,b1,h1⟩ := h12.mul_right h13
  obtain ⟨a2,b2,h2⟩ := h12.symm.mul_right h23
  obtain ⟨a3,b3,h3⟩ := h13.symm.mul_right h23.symm
  obtain ⟨t,ht1,ht2,ht3⟩ := crt_three h12 h13 h23 (c1*b1) (c2*b2) (c3*b3)
  refine ⟨t,?_,?_,?_⟩
  · have H : d1 ∣ (c1*b1)*(d2*d3)-c1 := ⟨-c1*a1,by linear_combination c1*h1⟩
    obtain ⟨portDvdWitness, portDvdEq⟩ := dvd_add (dvd_mul_of_dvd_left ht1 (d2*d3)) H
    refine ⟨portDvdWitness, ?_⟩
    rw [← portDvdEq] <;> ring
  · have H : d2 ∣ (c2*b2)*(d1*d3)-c2 := ⟨-c2*a2,by linear_combination c2*h2⟩
    obtain ⟨portDvdWitness, portDvdEq⟩ := dvd_add (dvd_mul_of_dvd_left ht2 (d1*d3)) H
    refine ⟨portDvdWitness, ?_⟩
    rw [← portDvdEq] <;> ring
  · have H : d3 ∣ (c3*b3)*(d1*d2)-c3 := ⟨-c3*a3,by linear_combination c3*h3⟩
    obtain ⟨portDvdWitness, portDvdEq⟩ := dvd_add (dvd_mul_of_dvd_left ht3 (d1*d2)) H
    refine ⟨portDvdWitness, ?_⟩
    rw [← portDvdEq] <;> ring

private theorem coordinate_modulus {d c s x t e o : ℤ} (hc : d ∣ c-s*x)
    (ht : d ∣ t*e-s) : d ∣ c-t*(e*x+d*o) := by
  have h := dvd_sub (dvd_sub hc (dvd_mul_of_dvd_left ht x)) (dvd_mul_left d (t*o))
  obtain ⟨portDvdWitness, portDvdEq⟩ := h
  refine ⟨portDvdWitness, ?_⟩
  rw [← portDvdEq] <;> ring

private theorem lift_coordinate {d1 d2 d3 : ℤ}
    (h12 : IsCoprime d1 d2) (h13 : IsCoprime d1 d3) (h23 : IsCoprime d2 d3)
    {s1 s2 s3 x1 x2 x3 c t : ℤ}
    (hc1 : d1 ∣ c-s1*x1) (hc2 : d2 ∣ c-s2*x2) (hc3 : d3 ∣ c-s3*x3)
    (ht1 : d1 ∣ t*(d2*d3)-s1) (ht2 : d2 ∣ t*(d1*d3)-s2) (ht3 : d3 ∣ t*(d1*d2)-s3) :
    d1*d2*d3 ∣ c-t*(d2*d3*x1+d1*d3*x2+d1*d2*x3) := by
  have hs1 : d1 ∣ c-t*(d2*d3*x1+d1*d3*x2+d1*d2*x3) := by
    obtain ⟨portDvdWitness, portDvdEq⟩ := coordinate_modulus (o := d3*x2+d2*x3) hc1 ht1
    refine ⟨portDvdWitness, ?_⟩
    rw [← portDvdEq] <;> ring
  have hs2 : d2 ∣ c-t*(d2*d3*x1+d1*d3*x2+d1*d2*x3) := by
    obtain ⟨portDvdWitness, portDvdEq⟩ := coordinate_modulus (o := d3*x1+d1*x3) hc2 ht2
    refine ⟨portDvdWitness, ?_⟩
    rw [← portDvdEq] <;> ring
  have hs3 : d3 ∣ c-t*(d2*d3*x1+d1*d3*x2+d1*d2*x3) := by
    obtain ⟨portDvdWitness, portDvdEq⟩ := coordinate_modulus (o := d2*x1+d1*x2) hc3 ht3
    refine ⟨portDvdWitness, ?_⟩
    rw [← portDvdEq] <;> ring
  exact (h13.mul_left h23).mul_dvd (h12.mul_dvd hs1 hs2) hs3

private theorem igcd3_one_of_primitive {d a b c : ℤ}
    (hprim : igcd3 a b c = 1) (h : d ∣ c) : igcd3 d a b = 1 := by
  let g := igcd3 d a b
  have H := dvd_igcd3_iff.mp (dvd_refl g)
  have hg : g ∣ igcd3 a b c := dvd_igcd3_iff.mpr ⟨H.2.1,H.2.2,H.1.trans h⟩
  exact Int.dvd_antisymm (igcd_nonneg ..) (by decide) (hprim ▸ hg) (one_dvd g)

private theorem igcd3_one_of_direction2 {v : Triple ℤ}
    (h : igcd3 v.a v.b v.c = 1) : igcd3 (d2 v) v.a v.b = 1 := by
  let d := igcd3 (d2 v) v.a v.b
  have H := dvd_igcd3_iff.mp (dvd_refl d)
  have Hc : d ∣ v.c := by
    simpa only [sub_sub_cancel] using dvd_sub (dvd_add H.2.1 H.2.2)
      (H.1.trans (igcd_left (v.a+v.b-v.c) (p v)))
  exact Int.dvd_antisymm (igcd_nonneg ..) (by decide)
    (h ▸ dvd_igcd3_iff.mpr ⟨H.2.1,H.2.2,Hc⟩) (one_dvd d)

private theorem igcd3_one_of_direction3 {v : Triple ℤ}
    (h : igcd3 v.a v.b v.c = 1) : igcd3 (d3 v) v.a (-v.c) = 1 := by
  let d := igcd3 (d3 v) v.a (-v.c)
  have H := dvd_igcd3_iff.mp (dvd_refl d)
  have Hb : d ∣ v.b := by
    simpa only [height,sub_sub_cancel] using
      dvd_sub H.2.1 (H.1.trans (igcd_left (height v) (tailNorm v)))
  exact Int.dvd_antisymm (igcd_nonneg ..) (by decide)
    (h ▸ dvd_igcd3_iff.mpr ⟨H.2.1,Hb,Int.dvd_neg.mp H.2.2⟩) (one_dvd d)

private theorem triple_ext {u v : Triple ℤ}
    (ha : u.a=v.a) (hb : u.b=v.b) (hc : u.c=v.c) : u=v := by
  cases u
  cases v
  simp_all



end Recovery
end FourCubes

open FourCubes
open FourCubes.Recovery

theorem solution (v : Triple ℤ) (hprim : igcd3 v.a v.b v.c = 1)
    (hh : 0 < height v) (h3 : ¬ (3 : ℤ) ∣ height v) (k : ℤ) :
    ∃ P : Parameters ℤ, recoveryVector P=v ∧
      P.D=(cubic v).content ∧ P.k=k := by
  obtain ⟨heq,h12,h13,h23⟩ := cubic_content hprim hh h3
  have hd1 : 0 < d1 v := igcd_pos_of_right_ne_zero (ne_of_gt (p_pos hh))
  have hd2 : 0 < d2 v := igcd_pos_of_right_ne_zero (ne_of_gt (p_pos hh))
  have hd3 : 0 < d3 v := by
    have H : 0 < igcd (tailNorm v) (height v) := igcd_pos_of_right_ne_zero (ne_of_gt hh)
    simpa only [igcd,d3,Int.gcd_comm] using H
  have hc1 : d1 v ∣ v.c := igcd_left ..
  have hc2 : d2 v ∣ v.a+v.b-v.c := igcd_left ..
  have hc3 : d3 v ∣ v.a-v.b := igcd_left ..
  obtain ⟨r1,s1,f1,hn1,ha1,hb1,_⟩ := Eisenstein.exists_norm_direction hd1
    (igcd_right (v.c) (p v)) (igcd3_one_of_primitive hprim hc1)
  obtain ⟨r2,s2,f2,hn2,ha2,hb2,_⟩ := Eisenstein.exists_norm_direction hd2
    (igcd_right (v.a+v.b-v.c) (p v)) (igcd3_one_of_direction2 hprim)
  have H3n : d3 v ∣ Eisenstein.norm v.a (-v.c) := by
    have hnorm : Eisenstein.norm v.a (-v.c) = tailNorm v := by
      simp only [Eisenstein.norm, tailNorm]
      ring
    rw [hnorm]
    exact igcd_right (height v) (tailNorm v)
  obtain ⟨r3,s3,f3,hn3,ha3,hc3',_⟩ := Eisenstein.exists_norm_direction hd3
    H3n (igcd3_one_of_direction3 hprim)
  have Hc1 : d1 v ∣ v.c-f1*0 := by simpa using hc1
  have Hc2 : d2 v ∣ v.c-f2*(r2+s2) := by
    obtain ⟨portDvdWitness, portDvdEq⟩ := dvd_sub (dvd_add ha2 hb2) hc2
    refine ⟨portDvdWitness, ?_⟩
    rw [← portDvdEq] <;> ring
  have Hb3 : d3 v ∣ v.b-f3*r3 := by
    obtain ⟨portDvdWitness, portDvdEq⟩ := dvd_sub ha3 hc3
    refine ⟨portDvdWitness, ?_⟩
    rw [← portDvdEq] <;> ring
  have Hc3 : d3 v ∣ v.c-f3*(-s3) := by
    obtain ⟨portDvdWitness, portDvdEq⟩ := Int.dvd_neg.mpr hc3'
    refine ⟨portDvdWitness, ?_⟩
    rw [← portDvdEq] <;> ring
  obtain ⟨t,ht1,ht2,ht3⟩ := crt_weighted h12 h13 h23 f1 f2 f3
  obtain ⟨u,hu⟩ := lift_coordinate h12 h13 h23 ha1 ha2 ha3 ht1 ht2 ht3
  obtain ⟨v0,hv⟩ := lift_coordinate h12 h13 h23 hb1 hb2 Hb3 ht1 ht2 ht3
  obtain ⟨n,hn⟩ := lift_coordinate h12 h13 h23 Hc1 Hc2 Hc3 ht1 ht2 ht3
  let P : Parameters ℤ := ⟨u,v0,n,r1,s1,r2,s2,r3,s3,t,k⟩
  have HP1 : P.d1 = d1 v := hn1
  have HP2 : P.d2 = d2 v := hn2
  have HP3 : P.d3 = d3 v := hn3
  have HPD : P.D = d1 v*d2 v*d3 v := by simp only [Parameters.D,HP1,HP2,HP3]
  refine ⟨P,?_,HPD.trans heq.symm,rfl⟩
  apply triple_ext
  · simp only [recoveryVector,HPD,HP1,HP2,HP3,P]
    linear_combination -hu
  · simp only [recoveryVector,HPD,HP1,HP2,HP3,P]
    linear_combination -hv
  · simp only [recoveryVector,HPD,HP1,HP2,HP3,P]
    linear_combination -hn
