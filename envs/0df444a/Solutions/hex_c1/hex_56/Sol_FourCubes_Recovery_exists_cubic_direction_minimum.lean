-- Prove2me | solution 1 for FourCubes.Recovery.exists_cubic_direction_minimum
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:51:09.619877+00:00
-- url     : https://prove2.me/submissions/4742eadc-8dac-48bb-bc28-1fb5d3ff3565

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered

set_option autoImplicit false


section

/-!
# The eleven-parameter four-cube formula

The forward formula is the one in the English v1.2 preprint. The definitions
follow its six linear forms and its four signed products. All evaluation uses
ring operations. The nonzero polynomial used for cancellation is distinct from
its value at a particular input, which is allowed to vanish.
-/

namespace FourCubes



namespace Eisenstein

variable {R : Type*} [CommRing R]





































end Eisenstein

open Eisenstein (conj generator lambda norm omega scalar)







namespace Quadruple

variable {R S : Type*}









private theorem cubeSum_scale [CommRing R] (d : R) (q : Quadruple R) :
    (q.scale d).cubeSum = d ^ 3 * q.cubeSum := by
  simp only [scale, cubeSum]
  ring





end Quadruple



section Formula

variable {R : Type*} [CommRing R]






























































end Formula








































end FourCubes

end

section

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
















namespace Quadruple











end Quadruple

namespace Recovery







































end Recovery
end FourCubes

end

section

namespace FourCubes
namespace Recovery

private theorem auxiliary_identity (A B : ℤ) (v : Triple ℤ) :
    (⟨A*v.a+B*v.c, A*v.c-B*v.a+B*v.c, -(A*v.b+B*v.c),
      -(A*v.c-B*v.b+B*v.c)⟩ : Quadruple ℤ).cubeSum =
      Eisenstein.norm A B * height v * (A*p v - B*q v) := by
  simp only [Quadruple.cubeSum, Eisenstein.norm, height, p, Recovery.q, j]
  ring

private theorem positive_igcd3 {a b c : ℤ} (ha : 0 < a) : 0 < igcd3 a b c := by
  have hd := (dvd_igcd3_iff.mp (dvd_refl (igcd3 a b c))).1
  have hn : igcd3 a b c ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hd
    omega
  exact lt_of_le_of_ne (igcd_nonneg ..) (Ne.symm hn)

/-- The cleared-denominator recovery of the primitive cubic direction, and
the exact proportionality identity of Section 3. -/
theorem _root_.solution (x : Quadruple ℤ) (hsum : x.cubeSum = 0)
    (ho : GoodOrder x) :
    ∃ v : Triple ℤ, 0 < height v ∧ ¬ (3 : ℤ) ∣ height v ∧
      igcd3 v.a v.b v.c = 1 ∧
      (cubic v).scale (-x.y-x.w) = x.scale (height v * p v) := by
  let A := x.x+x.z
  let B := -x.y-x.w
  let h0 := Eisenstein.norm A B
  let p0 := (A+B)*x.x-B*x.y
  let q0 := B*x.x+A*x.y
  have hab : (3 : ℤ) ∣ B-A := ho.2.1.dvd
  have hxy : (3 : ℤ) ∣ x.x+x.y := by
    simpa only [sub_zero] using ho.1.symm.dvd
  have hA : ¬ (3 : ℤ) ∣ A := by
    intro ha
    apply ho.2.2
    symm
    exact Int.modEq_iff_dvd.mpr (by simpa only [sub_zero] using ha)
  have hA0 : A ≠ 0 := fun ha => hA (ha ▸ dvd_zero (3 : ℤ))
  have hh0 : 0 < h0 := by
    have ha2 : 0 < A^2 := sq_pos_of_ne_zero hA0
    have h4 : 4*h0 = 3*A^2+(A+2*B)^2 := by
      dsimp [h0, Eisenstein.norm]
      ring
    have hp4 : 0 < 4*h0 := h4.symm ▸
      add_pos_of_pos_of_nonneg (mul_pos (by decide) ha2) (sq_nonneg _)
    omega
  have h3p : (3 : ℤ) ∣ p0 := by
    have H := dvd_sub (dvd_add (dvd_mul_of_dvd_right hxy (2*A))
      (dvd_mul_of_dvd_left hab (x.x-x.y))) (dvd_mul_right (3 : ℤ) (A*x.y))
    have he : 2*A*(x.x+x.y) + (B-A)*(x.x-x.y) - 3*(A*x.y) = p0 := by
      dsimp [p0]
      ring
    rwa [he] at H
  have h3q : (3 : ℤ) ∣ q0 := by
    have H := dvd_add (dvd_mul_of_dvd_right hxy A) (dvd_mul_of_dvd_left hab x.x)
    have he : A*(x.x+x.y) + (B-A)*x.x = q0 := by
      dsimp [q0]
      ring
    rwa [he] at H
  obtain ⟨j0,hj⟩ := hab
  have h0eq : h0 = 3*(A^2 + 3*j0*(A+j0)) := by
    dsimp [h0,Eisenstein.norm]
    linear_combination (2*A+B+3*j0) * hj
  have h3h0 : (3 : ℤ) ∣ h0 := ⟨_,h0eq⟩
  have h9h0 : ¬ (9 : ℤ) ∣ h0 := by
    intro h9
    have hm : 3*3 ∣ 3*(A^2 + 3*j0*(A+j0)) := by simpa [← h0eq] using h9
    have ha := (Int.mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)).mp hm
    have ha2 : (3 : ℤ) ∣ A^2 := by
      simpa only [add_sub_cancel_right, mul_assoc] using
        dvd_sub ha (dvd_mul_right (3 : ℤ) (j0*(A+j0)))
    have haa : (3 : ℤ) ∣ A*A := by simpa [pow_two] using ha2
    exact hA ((Int.prime_three.dvd_mul.mp haa).elim id id)
  let g := igcd3 h0 p0 q0
  have hg : 0 < g := positive_igcd3 hh0
  have hgn := ne_of_gt hg
  have hgall := dvd_igcd3_iff.mp (dvd_refl g)
  let h := h0/g
  let a := p0/g
  let c := q0/g
  let v : Triple ℤ := ⟨a,a-h,c⟩
  have hH : g*h = h0 := Int.mul_ediv_cancel_of_dvd hgall.1
  have hP : g*a = p0 := Int.mul_ediv_cancel_of_dvd hgall.2.1
  have hQ : g*c = q0 := Int.mul_ediv_cancel_of_dvd hgall.2.2
  have hv : height v = h := by simp [v,height]
  have hh : 0 < h := by
    by_contra! hhbad
    have hn := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hg) hhbad
    omega
  have hh3 : ¬ (3 : ℤ) ∣ h := by
    intro h3
    have hg3 : (3 : ℤ) ∣ g := dvd_igcd3_iff.mpr ⟨h3h0,h3p,h3q⟩
    have h9 := mul_dvd_mul hg3 h3
    rw [hH] at h9
    exact h9h0 h9
  have hprim : igcd3 v.a v.b v.c = 1 := by
    let k := igcd3 v.a v.b v.c
    have hk := dvd_igcd3_iff.mp (dvd_refl k)
    have hkh : k ∣ h := hv ▸ dvd_sub hk.1 hk.2.1
    have hkg : g*k ∣ g := dvd_igcd3_iff.mpr
      ⟨hH ▸ mul_dvd_mul_left g hkh, hP ▸ mul_dvd_mul_left g hk.1,
        hQ ▸ mul_dvd_mul_left g hk.2.2⟩
    have hk1 : k ∣ 1 := (Int.mul_dvd_mul_iff_left hgn).mp (by simpa using hkg)
    exact Int.dvd_antisymm (igcd_nonneg ..) (by decide) hk1 (one_dvd k)
  have hx0 : h0*x.x = A*p0+B*q0 := by dsimp [h0,p0,q0,Eisenstein.norm]; ring
  have hy0 : h0*x.y = A*q0-B*p0+B*q0 := by dsimp [h0,p0,q0,Eisenstein.norm]; ring
  have hx : h*x.x = A*v.a+B*v.c := by
    apply mul_left_cancel₀ hgn
    change g*(h*x.x) = g*(A*a+B*c)
    linear_combination hx0 + x.x * hH - A*hP - B*hQ
  have hy : h*x.y = A*v.c-B*v.a+B*v.c := by
    apply mul_left_cancel₀ hgn
    change g*(h*x.y) = g*(A*c-B*a+B*c)
    linear_combination hy0 + x.y*hH - A*hQ+B*hP-B*hQ
  have hz : h*x.z = -(A*v.b+B*v.c) := by
    dsimp [A,B,v] at hx ⊢
    linear_combination -hx
  have hw : h*x.w = -(A*v.c-B*v.b+B*v.c) := by
    dsimp [A,B,v] at hy ⊢
    linear_combination -hy
  have hscaled : (x.scale h).cubeSum = h0 * height v * (A*p v-B*q v) := by
    simp only [Quadruple.cubeSum, Quadruple.scale, hx, hy, hz, hw]
    exact auxiliary_identity A B v
  have hzero : h0 * height v * (A*p v-B*q v)=0 := by
    rw [← hscaled, Quadruple.cubeSum_scale, hsum, mul_zero]
  have hPQ : A*p v-B*q v=0 :=
    (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (ne_of_gt hh0) (hv ▸ ne_of_gt hh))
  refine ⟨v, hv ▸ hh, hv ▸ hh3,hprim, ?_⟩
  change (cubic v).scale B = x.scale (height v * p v)
  rw [hv]
  apply Quadruple.ext
  · simp only [Quadruple.scale,cubic,p,q,j,Eisenstein.norm] at hPQ ⊢
    linear_combination -v.a*hPQ - (v.a^2+v.a*v.b+v.b^2)*hx
  · simp only [Quadruple.scale,cubic,p,q,j,Eisenstein.norm] at hPQ ⊢
    linear_combination -v.c*hPQ - (v.a^2+v.a*v.b+v.b^2)*hy
  · simp only [Quadruple.scale,cubic,p,q,j,Eisenstein.norm] at hPQ ⊢
    linear_combination v.b*hPQ - (v.a^2+v.a*v.b+v.b^2)*hz
  · simp only [Quadruple.scale,cubic,p,q,j,Eisenstein.norm] at hPQ ⊢
    linear_combination v.c*hPQ - (v.a^2+v.a*v.b+v.b^2)*hw

end Recovery
end FourCubes

end
