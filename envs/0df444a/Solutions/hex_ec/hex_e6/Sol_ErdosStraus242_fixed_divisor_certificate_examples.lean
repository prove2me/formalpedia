-- Prove2me | solution 1 for ErdosStraus242.fixed_divisor_certificate_examples
-- status  : ACCEPTED   (prove)
-- author  : @bueno_ricardo
-- created : 2026-12-01T21:09:07.526557+00:00
-- url     : https://prove2.me/submissions/e7ace66d-3fe6-4a6b-b4de-a907ef880ca6

import Mathlib
import Definitions.hex_c0.hex_0a.Def_ErdosStraus242
private theorem ErdosStraus242.fixed_denominator_divisor_iff (n x r : ℕ) (hn : 0 < n) (hx : 0 < x) (hr : 0 < r) (hl : n + r = 4*x) :
    ((∃ y z : ℕ, 0 < y ∧ y < z ∧ x ≠ y ∧ x ≠ z ∧
      (4/n : ℚ) = 1/x + 1/y + 1/z) ↔ (∃ d e : ℕ, 0 < d ∧ d < e ∧ d*e = (n*x)^2 ∧
      r ∣ (n*x)+d ∧ r ∣ (n*x)+e ∧ x ≠ ((n*x)+d)/r ∧ x ≠ ((n*x)+e)/r)) ∧
    ((∃ d e : ℕ, 0 < d ∧ d < e ∧ d*e = (n*x)^2 ∧
      r ∣ (n*x)+d ∧ r ∣ (n*x)+e ∧ x ≠ ((n*x)+d)/r ∧ x ≠ ((n*x)+e)/r) → ErdosStraus242.IsErdosStraus n) := by
  let b := n*x
  have hb : 0 < b := Nat.mul_pos hn hx
  have alg (y z : ℕ) (hy : 0 < y) (hz : 0 < z) :
      ((4/n : ℚ) = 1/x + 1/y + 1/z) ↔ r*y*z = b*(y+z) := by
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
    have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
    have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
    dsimp [b]
    field_simp
    norm_cast
    constructor <;> intro h <;> nlinarith only [h, congrArg (fun a : ℕ => a*y*z) hl]
  have equiv : (∃ y z : ℕ, 0 < y ∧ y < z ∧ x ≠ y ∧ x ≠ z ∧
      (4/n : ℚ) = 1/x + 1/y + 1/z) ↔ (∃ d e : ℕ, 0 < d ∧ d < e ∧ d*e = b^2 ∧
      r ∣ b+d ∧ r ∣ b+e ∧ x ≠ (b+d)/r ∧ x ≠ (b+e)/r) := by
    constructor
    · rintro ⟨y,z,hy,hyz,hxy,hxz,h⟩
      have hrel := (alg y z hy (by omega)).mp h
      have hby : b < r*y := by
        by_contra! hh
        nlinarith [Nat.mul_le_mul_right z hh, Nat.mul_pos hb hy]
      have hlt := Nat.mul_lt_mul_of_pos_left hyz hr
      let d := r*y-b
      let e := r*z-b
      have hd : b+d = r*y := by dsimp [d]; omega
      have he : b+e = r*z := by dsimp [e]; omega
      have hdq : (b+d)/r = y := by rw [hd, Nat.mul_div_cancel_left _ hr]
      have heq : (b+e)/r = z := by rw [he, Nat.mul_div_cancel_left _ hr]
      refine ⟨d,e,by omega,by omega,?_,⟨y,hd⟩,⟨z,he⟩,by change x ≠ (b+d)/r; rwa [hdq],by change x ≠ (b+e)/r; rwa [heq]⟩
      nlinarith only [congrArg (fun a : ℕ => a*(b+e)) hd,
        congrArg (fun a : ℕ => r*y*a) he,
        congrArg (fun a : ℕ => r*a) hrel,
        congrArg (fun a : ℕ => b*a) hd, congrArg (fun a : ℕ => b*a) he]
    · rintro ⟨d,e,hd,hde,hprod,⟨y,hy⟩,⟨z,hz⟩,hxy,hxz⟩
      change b+d = r*y at hy
      change b+e = r*z at hz
      have hy0 : 0 < y := by by_contra! h; interval_cases y; simp_all
      have hyz : y < z := by
        by_contra! hh
        have := Nat.mul_le_mul_left r hh
        omega
      have hdq : (b+d)/r = y := by rw [hy, Nat.mul_div_cancel_left _ hr]
      have heq : (b+e)/r = z := by rw [hz, Nat.mul_div_cancel_left _ hr]
      refine ⟨y,z,hy0,hyz,by simpa only [← hdq] using hxy,by simpa only [← heq] using hxz,(alg y z hy0 (by omega)).mpr ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hr
      nlinarith only [hprod, congrArg (fun a : ℕ => a*(b+e)) hy,
        congrArg (fun a : ℕ => r*y*a) hz,
        congrArg (fun a : ℕ => b*a) hy, congrArg (fun a : ℕ => b*a) hz]
  refine ⟨equiv, ?_⟩
  intro h
  obtain ⟨y,z,hy,hyz,hxy,hxz,hs⟩ := equiv.mpr h
  by_cases h₁ : x < y
  · exact ⟨x,y,z,hx,h₁,hyz,hs⟩
  · by_cases h₂ : x < z
    · exact ⟨y,x,z,hy,by omega,h₂,by simpa only [add_comm (1/(x : ℚ)) (1/y)] using hs⟩
    · exact ⟨y,z,x,hy,hyz,by omega,by rw [hs]; ring⟩
private theorem ErdosStraus242.check37 :
    (814+2)/51 = (16 : ℕ) ∧ (814+331298)/51 = (6512 : ℕ) ∧
    ErdosStraus242.IsErdosStraus 37 := by
  refine ⟨by decide, by decide, ?_⟩
  apply (ErdosStraus242.fixed_denominator_divisor_iff 37 22 51 (by decide)
    (by decide) (by decide) (by decide)).2
  exact ⟨2,331298,by decide⟩

private theorem ErdosStraus242.layer7_from_divisor_certificate
    (t n : ℕ) (ht : 0 < t) (h : n + 7 = 748*t) : ErdosStraus242.IsErdosStraus n := by
  have hn : 5 ≤ n := by omega
  have hl : n+7 = 4*(187*t) := by omega
  apply (ErdosStraus242.fixed_denominator_divisor_iff n (187*t) 7
    (by omega) (by omega) (by decide) hl).2
  let u := n*t
  have hu : 0 < u := Nat.mul_pos (by omega) ht
  have hb : n*(187*t) = 187*u := by dsimp [u]; ring
  have hsmall : 187*t < 44*u :=
    Nat.mul_lt_mul_of_pos_right (by omega : 187 < 44*n) ht |>.trans_eq (by dsimp [u]; ring)
  rw [hb]
  refine ⟨121*u,289*u,by omega,by omega,by ring,⟨44*u,by ring⟩,
    ⟨68*u,by ring⟩,by omega,by omega⟩
theorem solution :
    ((814+2)/51 = (16 : ℕ) ∧ (814+331298)/51 = (6512 : ℕ) ∧ ErdosStraus242.IsErdosStraus 37) ∧
    (∀ t n : ℕ, 0 < t → n+7 = 748*t → ErdosStraus242.IsErdosStraus n) := by 
  exact ⟨ErdosStraus242.check37, ErdosStraus242.layer7_from_divisor_certificate⟩