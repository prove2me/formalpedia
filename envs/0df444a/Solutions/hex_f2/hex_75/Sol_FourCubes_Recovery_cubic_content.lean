-- Prove2me | solution 1 for FourCubes.Recovery.cubic_content
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-11T19:25:15.510784+00:00
-- url     : https://prove2.me/submissions/f23eb836-ed5f-4cc7-92e1-c761091bb6cc

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_14.hex_af.Def_FourCubes_Forward
import Definitions.hex_3f.hex_47.Def_FourCubes_CommonFactor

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



private theorem coprime_iff_igcd_eq_one {a b : ℤ} : IsCoprime a b ↔ igcd a b = 1 := by
  rw [Int.isCoprime_iff_gcd_eq_one, igcd]
  exact_mod_cast (Iff.rfl : Int.gcd a b = 1 ↔ Int.gcd a b = 1)

private theorem coprime_of_no_common_prime {a b : ℤ}
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → (p : ℤ) ∣ b → False) : IsCoprime a b := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  by_contra hn
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn
  have hpz : (p : ℤ) ∣ igcd a b := Int.natCast_dvd_natCast.mpr hpd
  exact h p hp (hpz.trans (igcd_left a b)) (hpz.trans (igcd_right a b))

private theorem prime_cannot_dvd_one {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ (1 : ℤ)) :
    False := by
  have hd' : p ∣ 1 := Int.natCast_dvd_natCast.mp (by exact mod_cast hd)
  exact hp.ne_one (Nat.dvd_one.mp hd')

private theorem no_common_prime_of_coprime {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (h : IsCoprime a b) (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) : False := by
  exact prime_cannot_dvd_one hp ((coprime_iff_igcd_eq_one.mp h) ▸ dvd_igcd ha hb)

private theorem no_common_prime_of_primitive {p : ℕ} (hp : p.Prime) {a b c : ℤ}
    (h : igcd3 a b c = 1) (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) (hc : (p : ℤ) ∣ c) :
    False := by
  exact prime_cannot_dvd_one hp (h ▸ dvd_igcd3_iff.mpr ⟨ha, hb, hc⟩)

private theorem three_coprime_of_not_dvd {x : ℤ} (hx : ¬ (3 : ℤ) ∣ x) :
    IsCoprime (3 : ℤ) x := by
  apply coprime_of_no_common_prime
  intro l hl h3 hxl
  have hm : l ∣ 3 := by exact_mod_cast h3
  rcases (Nat.dvd_prime Nat.prime_three).mp hm with h1 | h3
  · exact hl.ne_one h1
  · exact hx (by simpa [h3] using hxl)
private theorem prime_dvd_sq {p : ℕ} (hp : p.Prime) {a : ℤ}
    (h : (p : ℤ) ∣ a ^ 2) : (p : ℤ) ∣ a := by
  have H := (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp (by simpa [pow_two] using h)
  exact H.elim id id

namespace Quadruple



private theorem dvd_content_iff {d : ℤ} {q : Quadruple ℤ} :
    d ∣ q.content ↔ d ∣ q.x ∧ d ∣ q.y ∧ d ∣ q.z ∧ d ∣ q.w := by
  simp only [content, dvd_igcd_iff, and_assoc]

private theorem content_nonneg (q : Quadruple ℤ) : 0 ≤ q.content := igcd_nonneg _ _





end Quadruple

namespace Recovery











/-- The algebraic reductions of P and Q modulo the height. -/
private theorem height_dvd_P (v : Triple ℤ) : height v ∣ p v - 3 * v.a ^ 2 := by
  refine ⟨-(2*v.a + v.b), ?_⟩
  unfold height p Eisenstein.norm
  ring

private theorem height_dvd_Q (v : Triple ℤ) : height v ∣ q v - 3 * (v.a - v.c) ^ 2 := by
  refine ⟨3*v.c - 2*v.a - v.b, ?_⟩
  unfold height q p j Eisenstein.norm
  ring

private theorem height_dvd_X (v : Triple ℤ) :
    height v ∣ (cubic v).x - 3 * tailNorm v * v.a := by
  refine ⟨-(2*v.a + v.b) * (v.a + v.c) + 3*v.a*v.c, ?_⟩
  unfold cubic height tailNorm
  ring

private theorem height_dvd_Y (v : Triple ℤ) :
    height v ∣ (cubic v).y - 3 * tailNorm v * (v.c - v.a) := by
  refine ⟨-(2*v.a + v.b) * (2*v.c - v.a) + 3*v.c^2, ?_⟩
  unfold cubic height tailNorm
  ring

private theorem cubic_xz (v : Triple ℤ) :
    (cubic v).x + (cubic v).z = height v * q v := by
  unfold cubic height q p j Eisenstein.norm
  ring

private theorem cubic_yw (v : Triple ℤ) :
    (cubic v).y + (cubic v).w = - (height v * p v) := by
  unfold cubic height p Eisenstein.norm
  ring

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

private theorem three_coprime_p {v : Triple ℤ} (h3 : ¬ (3 : ℤ) ∣ height v) :
    IsCoprime (3 : ℤ) (p v) := by
  apply three_coprime_of_not_dvd
  intro hp
  have hdiff : (3 : ℤ) ∣ p v - height v ^ 2 := by
    refine ⟨v.a*v.b, ?_⟩
    unfold p height Eisenstein.norm
    ring
  have hs : (3 : ℤ) ∣ height v ^ 2 := by
    have hh := dvd_sub hp hdiff
    simpa only [sub_sub_cancel] using hh
  exact h3 (prime_dvd_sq Nat.prime_three hs)

private theorem d1_coprime_d2 {v : Triple ℤ} (hprim : igcd3 v.a v.b v.c = 1) :
    IsCoprime (d1 v) (d2 v) := by
  apply coprime_of_no_common_prime
  intro l hl h1 h2
  have hc := h1.trans (igcd_left v.c (p v))
  have hp := h1.trans (igcd_right v.c (p v))
  have hab := dvd_add (h2.trans (igcd_left (v.a + v.b - v.c) (p v))) hc
  have hab' : (l : ℤ) ∣ v.a + v.b := by simpa only [sub_add_cancel] using hab
  have hb2 : (l : ℤ) ∣ v.b ^ 2 := by
    have hs := dvd_sub hp (dvd_mul_of_dvd_right hab' v.a)
    obtain ⟨portDvdWitness, portDvdEq⟩ := hs
    refine ⟨portDvdWitness, ?_⟩
    rw [← portDvdEq] <;> (try unfold p Eisenstein.norm) <;> ring
  have hb := prime_dvd_sq hl hb2
  have ha : (l : ℤ) ∣ v.a := by simpa only [add_sub_cancel_right] using dvd_sub hab' hb
  exact no_common_prime_of_primitive hl hprim ha hb hc

private theorem pq_coprime_height {v : Triple ℤ} (hprim : igcd3 v.a v.b v.c = 1)
    (h3 : ¬ (3 : ℤ) ∣ height v) : IsCoprime (igcd (p v) (q v)) (height v) := by
  apply coprime_of_no_common_prime
  intro l hl hg hh
  have hp := hg.trans (igcd_left (p v) (q v))
  have hq := hg.trans (igcd_right (p v) (q v))
  have h3l : ¬ (l : ℤ) ∣ (3 : ℤ) :=
    fun h => no_common_prime_of_coprime hl
      (three_coprime_of_not_dvd h3) h hh
  have hprime := Nat.prime_iff_prime_int.mp hl
  have hsqA : (l : ℤ) ∣ 3 * v.a ^ 2 := by
    simpa only [sub_sub_cancel] using dvd_sub hp (hh.trans (height_dvd_P v))
  have hsqC : (l : ℤ) ∣ 3 * (v.a-v.c) ^ 2 := by
    simpa only [sub_sub_cancel] using dvd_sub hq (hh.trans (height_dvd_Q v))
  have ha : (l : ℤ) ∣ v.a := prime_dvd_sq hl ((hprime.dvd_mul.mp hsqA).resolve_left h3l)
  have hac : (l : ℤ) ∣ v.a - v.c :=
    prime_dvd_sq hl ((hprime.dvd_mul.mp hsqC).resolve_left h3l)
  have hb : (l : ℤ) ∣ v.b := by simpa only [height, sub_sub_cancel] using dvd_sub ha hh
  have hc : (l : ℤ) ∣ v.c := by simpa only [sub_sub_cancel] using dvd_sub ha hac
  exact no_common_prime_of_primitive hl hprim ha hb hc

private theorem pq_eq_gcd_p_j {v : Triple ℤ} (h3 : ¬ (3 : ℤ) ∣ height v) :
    igcd (p v) (q v) = igcd (p v) (j v) := by
  apply Int.dvd_antisymm (igcd_nonneg ..) (igcd_nonneg ..)
  · apply dvd_igcd (igcd_left ..)
    have hco := (three_coprime_p h3).symm.of_isCoprime_of_dvd_left (igcd_left (p v) (q v))
    apply hco.dvd_of_dvd_mul_left (y := 3)
    simpa only [q, sub_sub_cancel] using dvd_sub (igcd_left (p v) (q v)) (igcd_right (p v) (q v))
  · apply dvd_igcd (igcd_left ..)
    exact dvd_sub (igcd_left ..) (dvd_mul_of_dvd_right (igcd_right ..) 3)

private theorem gcd_j_eq_two {v : Triple ℤ} (hprim : igcd3 v.a v.b v.c = 1) :
    igcd (p v) (j v) = d1 v * d2 v := by
  have h1p : d1 v ∣ p v := igcd_right ..
  have h2p : d2 v ∣ p v := igcd_right ..
  have h1c : d1 v ∣ v.c := igcd_left ..
  have h2b : d2 v ∣ v.a + v.b - v.c := igcd_left ..
  have co := d1_coprime_d2 hprim
  apply Int.dvd_antisymm (igcd_nonneg ..) (mul_nonneg (igcd_nonneg ..) (igcd_nonneg ..))
  · let g := igcd (p v) (j v)
    have hg₁ : g ∣ p v := igcd_left ..
    have hg₂ : g ∣ j v := igcd_right ..
    let x := Int.gcdA v.c (p v)
    let y := Int.gcdB v.c (p v)
    let z := Int.gcdA (v.a + v.b - v.c) (p v)
    let w := Int.gcdB (v.a + v.b - v.c) (p v)
    have ha : d1 v = v.c * x + p v * y := Int.gcd_eq_gcd_ab ..
    have hb : d2 v = (v.a + v.b - v.c) * z + p v * w := Int.gcd_eq_gcd_ab ..
    have hh := dvd_add (dvd_mul_of_dvd_left hg₂ (x*z))
      (dvd_mul_of_dvd_left hg₁ (v.c*x*w + (v.a + v.b - v.c)*z*y + p v*y*w))
    obtain ⟨portDvdWitness, portDvdEq⟩ := hh
    refine ⟨portDvdWitness, ?_⟩
    calc
      d1 v * d2 v =
          j v * (x*z) + p v * (v.c*x*w + (v.a + v.b - v.c)*z*y + p v*y*w) := by
        rw [ha,hb]
        unfold j
        ring
      _ = g * portDvdWitness := portDvdEq
  · exact dvd_igcd (co.mul_dvd h1p h2p) (mul_dvd_mul h1c h2b)

private theorem div_XY_height {v : Triple ℤ} (hprim : igcd3 v.a v.b v.c = 1)
    (h3 : ¬ (3 : ℤ) ∣ height v) :
    igcd3 (height v) (cubic v).x (cubic v).y = d3 v := by
  let h := height v
  let f := cubic v
  let g := igcd3 h f.x f.y
  let d := d3 v
  have gh : g ∣ h := dvd_igcd3_iff.mp (dvd_refl g) |>.1
  have gx : g ∣ f.x := dvd_igcd3_iff.mp (dvd_refl g) |>.2.1
  have gy : g ∣ f.y := dvd_igcd3_iff.mp (dvd_refl g) |>.2.2
  have g3 := (three_coprime_of_not_dvd h3).symm.of_isCoprime_of_dvd_left gh
  have ha : g ∣ 3 * tailNorm v * v.a := by
    change g ∣ (cubic v).x at gx
    simpa only [sub_sub_cancel] using dvd_sub gx (gh.trans (height_dvd_X v))
  have hb : g ∣ 3 * tailNorm v * (v.c - v.a) := by
    change g ∣ (cubic v).y at gy
    simpa only [sub_sub_cancel] using dvd_sub gy (gh.trans (height_dvd_Y v))
  have ga : g ∣ tailNorm v * v.a := g3.dvd_of_dvd_mul_left (by simpa [mul_assoc] using ha)
  have gc : g ∣ tailNorm v * (v.c - v.a) :=
    g3.dvd_of_dvd_mul_left (by simpa [mul_assoc] using hb)
  have gb : g ∣ tailNorm v * v.b := by
    have H := dvd_sub ga (dvd_mul_of_dvd_right gh (tailNorm v))
    obtain ⟨portDvdWitness, portDvdEq⟩ := H
    refine ⟨portDvdWitness, ?_⟩
    rw [← portDvdEq] <;> (try dsimp [h, height]) <;> ring
  have gv : g ∣ tailNorm v * v.c := by
    obtain ⟨portDvdWitness, portDvdEq⟩ := dvd_add ga gc
    refine ⟨portDvdWitness, ?_⟩
    rw [← portDvdEq] <;> ring
  have ge : g ∣ tailNorm v := by
    have H : g ∣ igcd3 (tailNorm v * v.a) (tailNorm v * v.b) (tailNorm v * v.c) :=
      dvd_igcd3_iff.mpr ⟨ga,gb,gv⟩
    have htn : 0 ≤ tailNorm v := by
      have he : 4*tailNorm v = (v.a+v.c)^2+3*(v.a-v.c)^2 := by
        unfold tailNorm
        ring
      have h4 : 0 ≤ 4*tailNorm v := he.symm ▸
        add_nonneg (sq_nonneg _) (mul_nonneg (by decide) (sq_nonneg _))
      omega
    have heq : igcd3 (tailNorm v * v.a) (tailNorm v * v.b) (tailNorm v * v.c) =
        tailNorm v := by
      have Hprim : v.a.gcd ↑(v.b.gcd v.c) = 1 := by
        unfold igcd3 igcd at hprim
        exact_mod_cast hprim
      simp only [igcd3, igcd, Int.gcd_mul_left, Nat.cast_mul, Int.natAbs_of_nonneg htn,
        Hprim, mul_one]
    rwa [heq] at H
  have hdH : d ∣ h := igcd_left ..
  have hdN : d ∣ tailNorm v := igcd_right ..
  have hdX : d ∣ f.x := by
    have H := dvd_add (hdH.trans (height_dvd_X v))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdN (3 : ℤ)) v.a)
    change d ∣ (cubic v).x
    simpa only [sub_add_cancel] using H
  have hdY : d ∣ f.y := by
    have H := dvd_add (hdH.trans (height_dvd_Y v))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdN (3 : ℤ)) (v.c-v.a))
    change d ∣ (cubic v).y
    simpa only [sub_add_cancel] using H
  exact Int.dvd_antisymm (igcd_nonneg ..) (igcd_nonneg ..)
    (dvd_igcd gh ge) (dvd_igcd3_iff.mpr ⟨hdH,hdX,hdY⟩)



end Recovery
end FourCubes

open FourCubes
open FourCubes.Recovery

theorem solution {v : Triple ℤ} (hprim : igcd3 v.a v.b v.c = 1)
    (hh : 0 < height v) (h3 : ¬ (3 : ℤ) ∣ height v) :
    (cubic v).content = d1 v * d2 v * d3 v ∧
    IsCoprime (d1 v) (d2 v) ∧ IsCoprime (d1 v) (d3 v) ∧ IsCoprime (d2 v) (d3 v) := by
  let g := igcd (p v) (q v)
  let h := height v
  let f := cubic v
  let d := d3 v
  have hgprod : g = d1 v * d2 v := (pq_eq_gcd_p_j h3).trans (gcd_j_eq_two hprim)
  have hgh := pq_coprime_height hprim h3
  have hgd := hgh.of_isCoprime_of_dvd_right (igcd_left (height v) (tailNorm v))
  have hg1 : d1 v ∣ g := by rw [hgprod]; exact dvd_mul_right ..
  have hg2 : d2 v ∣ g := by rw [hgprod]; exact dvd_mul_left ..
  have hgF : g ∣ f.content := by
    apply Quadruple.dvd_content_iff.mpr
    have hp : g ∣ p v := igcd_left ..
    have hq : g ∣ q v := igcd_right ..
    simp only [f, cubic, p, q, j, Eisenstein.norm, mul_assoc] at hp hq ⊢
    exact ⟨dvd_add (dvd_mul_of_dvd_left hq _) (dvd_mul_of_dvd_left hp _),
      dvd_add (dvd_mul_of_dvd_left hq _) (dvd_mul_of_dvd_left hp _),
      dvd_sub (Int.dvd_neg.mpr (dvd_mul_of_dvd_left hq _)) (dvd_mul_of_dvd_left hp _),
      dvd_add (Int.dvd_neg.mpr (dvd_mul_of_dvd_left hq _)) (dvd_mul_of_dvd_left hp _)⟩
  have hF := Quadruple.dvd_content_iff.mp (dvd_refl f.content)
  have hhq : f.content ∣ h * q v := by rw [← cubic_xz]; exact dvd_add hF.1 hF.2.2.1
  have hhp : f.content ∣ h * p v := by
    rw [← Int.dvd_neg, ← cubic_yw]
    exact dvd_add hF.2.1 hF.2.2.2
  have hFg : f.content ∣ h * g := by
    have heq : igcd (h * p v) (h * q v) = h * g := by
      have hn : 0 ≤ h := le_of_lt hh
      simp only [igcd, Int.gcd_mul_left, Nat.cast_mul, Int.natAbs_of_nonneg hn, g]
    exact heq ▸ dvd_igcd hhp hhq
  have hgne : g ≠ 0 := by
    have gp : g ∣ p v := igcd_left ..
    intro hg
    rw [hg, zero_dvd_iff] at gp
    exact (ne_of_gt (p_pos hh)) gp
  obtain ⟨s, hs⟩ := hgF
  have hsh : s ∣ h := by
    rw [hs, mul_comm h g] at hFg
    exact (Int.mul_dvd_mul_iff_left hgne).mp hFg
  have hsx : s ∣ f.x := (dvd_mul_left s g).trans (hs ▸ hF.1)
  have hsy : s ∣ f.y := (dvd_mul_left s g).trans (hs ▸ hF.2.1)
  have hsd : s ∣ d := by
    change s ∣ d3 v
    rw [← div_XY_height hprim h3]
    exact dvd_igcd3_iff.mpr ⟨hsh,hsx,hsy⟩
  have hdF : d ∣ f.content := by
    have hh' := dvd_igcd3_iff.mp (dvd_refl (igcd3 h f.x f.y))
    rw [show igcd3 h f.x f.y = d from div_XY_height hprim h3] at hh'
    apply Quadruple.dvd_content_iff.mpr
    refine ⟨hh'.2.1, hh'.2.2, ?_, ?_⟩
    · have hdif := dvd_sub (dvd_mul_of_dvd_left hh'.1 (q v)) hh'.2.1
      rwa [← cubic_xz, add_sub_cancel_left] at hdif
    · have hdif := dvd_sub (Int.dvd_neg.mpr (dvd_mul_of_dvd_left hh'.1 (p v))) hh'.2.2
      rwa [← cubic_yw, add_sub_cancel_left] at hdif
  have hEq : f.content = g*d := by
    apply Int.dvd_antisymm f.content_nonneg (mul_nonneg (igcd_nonneg ..) (igcd_nonneg ..))
    · rw [hs]
      exact mul_dvd_mul_left g hsd
    · exact hgd.mul_dvd ⟨s,hs⟩ hdF
  exact ⟨hEq.trans (by rw [hgprod]), d1_coprime_d2 hprim,
    hgd.of_isCoprime_of_dvd_left hg1, hgd.of_isCoprime_of_dvd_left hg2⟩
