-- Prove2me | solution 1 for hilbert_gregory_prime_once
-- status  : ACCEPTED   (prove)
-- author  : @bueno_ricardo
-- created : 2026-12-02T00:36:00.747165+00:00
-- url     : https://prove2.me/submissions/e92c882e-9a5d-49dd-95c9-b5323fab27d0

import Mathlib

theorem solution (r p : ℕ) (hr : 0 < r)
    (hp : p.Prime) (hpr : p = 2*r+1) :
    let m := 2*r
    let F := m.factorial
    let G : Polynomial ℤ := ∏ j ∈ Finset.range m,
      (Polynomial.X - Polynomial.C (2*(j : ℤ)+1))
    let lower (k : ℕ) : ℤ := ∑ l ∈ Finset.range (m+1),
      if k ≤ l ∧ l-k < m ∧ Even k then
        (-1 : ℤ)^(k/2) * G.coeff l * (2 : ℤ)^(l+1) *
          (l.choose k : ℤ) * ((F / (l-k+1) : ℕ) : ℤ)
      else 0
    let q (k : ℕ) : ℚ := Rat.divInt
      ((p : ℤ)*lower k + (if k = 0 then ((2^(m+1)*F : ℕ) : ℤ) else 0))
      ((p * (2^m*F^2) : ℕ) : ℤ)
    let entry (ij : ℕ × ℕ) := (ij.1+ij.2+1) *
      (r+1+ij.1).choose (r-ij.2) * (r+1+ij.2).choose (r-ij.1) *
      (ij.1+ij.2).choose ij.1 ^ 2
    let s := Finset.range (r+1)
    let once (v : ℕ) := p ∣ v ∧ ¬ p^2 ∣ v
    once ((Finset.range (m+1)).lcm (fun k => (q k).den)) ∧
      once ((s ×ˢ s).lcm entry) ∧
      once (∏ j ∈ s, ((2*j+1) * (2*j).choose j ^ 2)) := by
  intro m F G lower q entry s once
  have hm : m = 2*r := rfl
  have hpm : p = m+1 := by omega
  have hF : ¬ p ∣ F := fun h => (by omega : ¬p ≤ m) (hp.dvd_factorial.mp h)
  have h2 : ¬ p ∣ 2 := fun h => (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) h)
  have noSq {v u : ℕ} (h : v ∣ p*u) (hu : ¬p ∣ u) : ¬p^2 ∣ v := by
    intro bad
    exact hu (Nat.dvd_of_mul_dvd_mul_left hp.pos (by simpa [pow_two] using bad.trans h))
  have ch {a k : ℕ} (hk : k ≤ a) : a.choose k ∣ a.factorial := by
    exact ⟨k.factorial * (a-k).factorial, by rw [← Nat.choose_mul_factorial_mul_factorial hk, Nat.mul_assoc]⟩
  have small {a k : ℕ} (hk : k ≤ a) (ha : a ≤ m) : a.choose k ∣ F :=
    (ch hk).trans (Nat.factorial_dvd_factorial ha)
  have big {k : ℕ} (hk : k ≤ p) : p.choose k ∣ p*F := by
    have h := ch hk
    simpa only [hpm, Nat.factorial_succ] using h
  have unitPow (j : ℕ) : ¬ p ∣ F^j := fun h => hF (hp.dvd_of_dvd_pow h)
  constructor
  · have hU : ¬ p ∣ 2^m*F^2 := fun h => (hp.dvd_mul.mp h).elim
        (fun b => h2 (hp.dvd_of_dvd_pow b)) (unitPow 2)
    have hLead : ¬ p ∣ 2^(m+1)*F := fun h => (hp.dvd_mul.mp h).elim
        (fun b => h2 (hp.dvd_of_dvd_pow b)) hF
    have hden (k : ℕ) : (q k).den ∣ p*(2^m*F^2) :=
      Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
    have key : p ∣ (q 0).den := by
      have hpos : 0 < p*(2^m*F^2) := by
        have := hp.pos
        have : 0 < F := Nat.factorial_pos _
        positivity
      obtain ⟨c, hn, hd⟩ := Rat.num_den_mk (q := q 0) (n := (p : ℤ)*lower 0 + ↑(2^(m+1)*F : ℕ))
        (d := ((p*(2^m*F^2) : ℕ) : ℤ)) (by exact_mod_cast hpos.ne') (by simp [q])
      have hpc : ¬(p : ℤ) ∣ c := by
        intro hc
        have hsum := hn.symm ▸ (dvd_mul_of_dvd_left hc (q 0).num)
        exact hLead (Int.natCast_dvd_natCast.mp ((dvd_add_right (dvd_mul_right (p : ℤ) (lower 0))).mp hsum))
      have hdvd : (p : ℤ) ∣ c * ↑(q 0).den := by
        rw [← hd]
        exact_mod_cast (dvd_mul_right p (2^m*F^2))
      exact Int.natCast_dvd_natCast.mp (((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hdvd).resolve_left hpc)
    exact ⟨key.trans (Finset.dvd_lcm (Finset.mem_range.mpr (by omega : 0 < m+1))),
      noSq (Finset.lcm_dvd_iff.mpr (fun k _ => hden k)) hU⟩
  constructor
  · have corner : entry (r,r) = p * (2*r).choose r ^ 2 := by
      simp [entry, ← two_mul, hpr]
    have memr : r ∈ s := Finset.mem_range.mpr (by omega)
    have upper : (s ×ˢ s).lcm entry ∣ p * F^5 := by
      apply Finset.lcm_dvd_iff.mpr
      rintro ⟨i,j⟩ hij
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
      have hi' : i ≤ r := by have := Finset.mem_range.mp hi; omega
      have hj' : j ≤ r := by have := Finset.mem_range.mp hj; omega
      have d := small (a := i+j) (k := i) (by omega) (by omega)
      have dd := Nat.mul_dvd_mul d d
      by_cases h : i = r ∧ j = r
      · rcases h with ⟨rfl,rfl⟩
        rw [corner]
        have d' : (2*j).choose j ^ 2 ∣ F^2 := by simpa [two_mul, pow_two] using dd
        exact Nat.mul_dvd_mul dvd_rfl (d'.trans (pow_dvd_pow F (by decide : 2 ≤ 5)))
      have a := Nat.dvd_factorial (m := i+j+1) (n := m) (by omega) (by omega)
      by_cases e : i = r
      · have b : (r+1+i).choose (r-j) ∣ p*F := by
          rw [show r+1+i = p by omega]; exact big (by omega)
        have c := small (a := r+1+j) (k := r-i) (by omega) (by omega)
        simpa only [entry, pow_succ, pow_zero, one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
          Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul a b) c) dd
      · have b := small (a := r+1+i) (k := r-j) (by omega) (by omega)
        have c : (r+1+j).choose (r-i) ∣ p*F := by
          by_cases e' : j = r
          · rw [show r+1+j = p by omega]; exact big (by omega)
          · exact (small (by omega) (by omega)).trans (dvd_mul_left F p)
        simpa only [entry, pow_succ, pow_zero, one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
          Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul a b) c) dd
    exact ⟨(show p ∣ entry (r,r) by rw [corner]; exact dvd_mul_right _ _).trans
      (Finset.dvd_lcm (Finset.mem_product.mpr ⟨memr,memr⟩)), noSq upper (unitPow 5)⟩
  · change once (∏ j ∈ Finset.range (r+1), ((2*j+1) * (2*j).choose j ^ 2))
    rw [Finset.prod_range_succ, ← hpr]
    let V := (∏ j ∈ Finset.range r, ((2*j+1) * (2*j).choose j ^ 2)) * (2*r).choose r ^ 2
    have hv : ¬p ∣ V := by
      intro h
      rcases hp.dvd_mul.mp h with hprod | hb
      · obtain ⟨j,hj,hbad⟩ := (hp.prime.dvd_finsetProd_iff _).mp hprod
        have hj' := Finset.mem_range.mp hj
        rcases hp.dvd_mul.mp hbad with hodd | hch
        · exact hF (hodd.trans (Nat.dvd_factorial (by omega) (by omega)))
        · exact hF ((hp.dvd_of_dvd_pow hch).trans (small (by omega) (by omega)))
      · exact hF ((hp.dvd_of_dvd_pow hb).trans (small (by omega) (by omega)))
    change p ∣ _ ∧ ¬p^2 ∣ _
    rw [show (∏ j ∈ Finset.range r, ((2*j+1) * (2*j).choose j ^ 2)) * (p*(2*r).choose r^2) = p*V by dsimp [V]; ring]
    exact ⟨dvd_mul_right _ _, noSq dvd_rfl hv⟩
