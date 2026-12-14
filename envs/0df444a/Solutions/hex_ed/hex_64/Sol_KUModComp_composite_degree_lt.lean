-- Prove2me | solution 1 for KUModComp.composite_degree_lt
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:27:53.215909+00:00
-- url     : https://prove2.me/submissions/1f20993f-dfb3-4a20-9f41-33b96ba4f3ca

import Mathlib
import Definitions.hex_cd.hex_13.Def_KUModComp_psi
import Definitions.hex_b0.hex_69.Def_KUModComp_modCompSpec

open Polynomial

open KUModComp

namespace P2M_ed640bf3

lemma modU_natDegree_le {R : Type*} [CommRing R] (p hp : R[X]) (u : Rˣ)
    (hu : hp.leadingCoeff = (u : R)) : (modU p hp u).natDegree ≤ hp.natDegree := by
  unfold modU
  have hmon : (hp * C ((u⁻¹ : Rˣ) : R)).Monic := by
    apply Polynomial.monic_mul_C_of_leadingCoeff_mul_eq_one
    rw [hu]
    simp
  calc (p %ₘ (hp * C ((u⁻¹ : Rˣ) : R))).natDegree
      ≤ (hp * C ((u⁻¹ : Rˣ) : R)).natDegree := Polynomial.natDegree_modByMonic_le p hmon
    _ ≤ hp.natDegree := Polynomial.natDegree_mul_C_le _ _

lemma psi_monomial {R : Type*} [CommRing R] {m : ℕ} (h ℓ : ℕ) (e : Fin m →₀ ℕ) (a : R) :
    psi h ℓ (MvPolynomial.monomial e a) = MvPolynomial.monomial (psiExp h ℓ e) a := by
  have h1 : MvPolynomial.monomial e a = a • MvPolynomial.monomial e (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have h2 : (MvPolynomial.monomial e (1 : R)) = MvPolynomial.basisMonomials (Fin m) R e := by
    simp [MvPolynomial.coe_basisMonomials]
  rw [h1, map_smul, h2]
  unfold psi
  rw [Module.Basis.constr_basis, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

lemma psiExp_le {m : ℕ} (h ℓ : ℕ) (hh : 1 ≤ h) (e : Fin m →₀ ℕ) (p : Fin m × Fin ℓ) :
    psiExp h ℓ e p ≤ h - 1 := by
  have : psiExp h ℓ e p = e p.1 / h ^ (p.2 : ℕ) % h := by
    simp [psiExp]
  rw [this]
  have := Nat.mod_lt (e p.1 / h ^ (p.2 : ℕ)) (show h > 0 by omega)
  omega

lemma key {R : Type*} [CommRing R] {m ℓ : ℕ} (d₀ B : ℕ) (hd₀ : 1 ≤ d₀)
    (G : Fin m × Fin ℓ → R[X]) (hG : ∀ p, (G p).natDegree ≤ B)
    (f : MvPolynomial (Fin m) R) :
    (MvPolynomial.aeval G (psi d₀ ℓ f)).natDegree ≤ m * ℓ * ((d₀ - 1) * B) := by
  induction f using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [psi_monomial, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    unfold Finsupp.prod
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hterm : ∀ x ∈ (psiExp d₀ ℓ e).support,
        (G x ^ (psiExp d₀ ℓ e) x).natDegree ≤ (d₀ - 1) * B := by
      intro x _
      refine Polynomial.natDegree_pow_le.trans ?_
      exact Nat.mul_le_mul (psiExp_le d₀ ℓ hd₀ e x) (hG x)
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [smul_eq_mul]
    apply Nat.mul_le_mul_right
    calc (psiExp d₀ ℓ e).support.card ≤ (Finset.univ : Finset (Fin m × Fin ℓ)).card :=
          Finset.card_le_univ _
      _ = m * ℓ := by simp
  | add p q hp hq =>
    rw [map_add, map_add]
    exact Polynomial.natDegree_add_le_of_degree_le hp hq

end P2M_ed640bf3

open P2M_ed640bf3 in
theorem solution {R : Type*} [CommRing R] {m : ℕ} (d d₀ N : ℕ) (hd₀ : 2 ≤ d₀)
    (hd : d₀ < d) (hm : 1 ≤ m) (hN : 1 ≤ N)
    (f : MvPolynomial (Fin m) R) (hf : ∀ i, f.degreeOf i ≤ d - 1)
    (g : Fin m → R[X]) (hg : ∀ i, (g i).natDegree ≤ N - 1)
    (hp : R[X]) (hpN : hp.natDegree ≤ N - 1) (u : Rˣ) (hu : hp.leadingCoeff = (u : R)) :
    (MvPolynomial.aeval
        (fun p : Fin m × Fin (Nat.clog d₀ d) => modU (g p.1 ^ (d₀ ^ (p.2 : ℕ))) hp u)
        (psi d₀ (Nat.clog d₀ d) f)).degree < ((N * m * Nat.clog d₀ d * d₀ : ℕ) : WithBot ℕ) := by
  have hℓpos : 0 < Nat.clog d₀ d := Nat.clog_pos (by omega) (by omega)
  have hGdeg : ∀ p : Fin m × Fin (Nat.clog d₀ d),
      (modU (g p.1 ^ (d₀ ^ (p.2 : ℕ))) hp u).natDegree ≤ N - 1 := fun p =>
    (modU_natDegree_le _ hp u hu).trans hpN
  have hk := key d₀ (N - 1) (by omega) _ hGdeg f
  refine (Polynomial.degree_le_natDegree).trans_lt ?_
  refine WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hk ?_)
  obtain ⟨a, rfl⟩ : ∃ a, d₀ = a + 1 := ⟨d₀ - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, N = b + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hmℓ : 0 < m * Nat.clog (a + 1) d := Nat.mul_pos (by omega) hℓpos
  have hab : a * b < (a + 1) * (b + 1) := by nlinarith
  calc m * Nat.clog (a + 1) d * (a * b) < m * Nat.clog (a + 1) d * ((a + 1) * (b + 1)) :=
        Nat.mul_lt_mul_of_pos_left hab hmℓ
    _ = (b + 1) * m * Nat.clog (a + 1) d * (a + 1) := by ring
