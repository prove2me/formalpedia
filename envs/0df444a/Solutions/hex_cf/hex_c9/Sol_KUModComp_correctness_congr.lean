-- Prove2me | solution 1 for KUModComp.correctness_congr
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:45:07.774657+00:00
-- url     : https://prove2.me/submissions/fe248246-8ef2-4c90-8be5-71cd65f9abce

import Mathlib
import Definitions.hex_cd.hex_13.Def_KUModComp_psi
import Definitions.hex_b0.hex_69.Def_KUModComp_modCompSpec

open Polynomial

open KUModComp

namespace P2M_cfc9664c

/-- `psi` on a monomial. -/
lemma psi_monomial {R : Type*} [CommRing R] {m : ℕ} (h ℓ : ℕ) (e : Fin m →₀ ℕ) (c : R) :
    psi h ℓ (MvPolynomial.monomial e c) = MvPolynomial.monomial (psiExp h ℓ e) c := by
  have h1 : MvPolynomial.monomial e c = c • (MvPolynomial.basisMonomials (Fin m) R) e := by
    simp [MvPolynomial.smul_monomial]
  rw [h1, map_smul]
  unfold psi
  rw [Module.Basis.constr_basis]
  simp [MvPolynomial.smul_monomial]

/-- Base-`b` digit expansion: the first `ℓ` digits reconstruct `n % b ^ ℓ`. -/
lemma digits_sum (b n ℓ : ℕ) :
    ∑ j ∈ Finset.range ℓ, b ^ j * (n / b ^ j % b) = n % b ^ ℓ := by
  induction ℓ with
  | zero => rw [Finset.sum_range_zero, pow_zero, Nat.mod_one]
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ]

/-- Evaluation of a multivariate polynomial respects congruences modulo `q`. -/
lemma congr_aeval {R : Type*} [CommRing R] {σ : Type*} (q : R[X]) (F : MvPolynomial σ R)
    (G G' : σ → R[X]) (hG : ∀ i, q ∣ G' i - G i) :
    q ∣ MvPolynomial.aeval G' F - MvPolynomial.aeval G F := by
  set I := Ideal.span ({q} : Set R[X])
  have : (Ideal.Quotient.mkₐ R I) (MvPolynomial.aeval G' F)
      = (Ideal.Quotient.mkₐ R I) (MvPolynomial.aeval G F) := by
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
    have hfun : (fun i => (Ideal.Quotient.mkₐ R I) (G' i))
        = (fun i => (Ideal.Quotient.mkₐ R I) (G i)) := by
      funext i
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton.mpr (hG i)
    rw [hfun]
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] at this
  exact Ideal.mem_span_singleton.mp this

/-- The exact (non-modular) identity `f'(g_i^{d₀^j}) = f(g_i)`. -/
lemma key {R : Type*} [CommRing R] {m : ℕ} (d d₀ : ℕ) (hd₀ : 2 ≤ d₀)
    (f : MvPolynomial (Fin m) R) (hf : ∀ i, f.degreeOf i ≤ d - 1) (g : Fin m → R[X]) :
    MvPolynomial.aeval (fun p : Fin m × Fin (Nat.clog d₀ d) => g p.1 ^ (d₀ ^ (p.2 : ℕ)))
      (psi d₀ (Nat.clog d₀ d) f) = MvPolynomial.aeval g f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [psi_monomial, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hlt : e i < d₀ ^ (Nat.clog d₀ d) := by
    have h1 := MvPolynomial.monomial_le_degreeOf i he
    have h2 := hf i
    have h3 := Nat.le_pow_clog (by omega : 1 < d₀) d
    have h4 : 0 < d₀ ^ (Nat.clog d₀ d) := by positivity
    omega
  simp only [psiExp, Finsupp.coe_equivFunOnFinite_symm]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j => d₀ ^ j * (e i / d₀ ^ j % d₀)), digits_sum,
    Nat.mod_eq_of_lt hlt]

end P2M_cfc9664c

open P2M_cfc9664c

theorem solution {R : Type*} [CommRing R] {m : ℕ} (d d₀ : ℕ) (hd₀ : 2 ≤ d₀)
    (f : MvPolynomial (Fin m) R) (hf : ∀ i, f.degreeOf i ≤ d - 1)
    (g : Fin m → R[X]) (hp : R[X]) (u : Rˣ) (hu : hp.leadingCoeff = (u : R)) :
    modU (MvPolynomial.aeval
        (fun p : Fin m × Fin (Nat.clog d₀ d) => modU (g p.1 ^ (d₀ ^ (p.2 : ℕ))) hp u)
        (psi d₀ (Nat.clog d₀ d) f)) hp u
      = modU (MvPolynomial.aeval g f) hp u := by
  have hmon : (hp * C ((u⁻¹ : Rˣ) : R)).Monic := by
    apply monic_mul_C_of_leadingCoeff_mul_eq_one
    rw [hu]
    simp
  unfold modU
  apply modByMonic_eq_of_dvd_sub hmon
  rw [← key d d₀ hd₀ f hf g]
  apply congr_aeval
  intro i
  have := modByMonic_add_div (g i.1 ^ (d₀ ^ (i.2 : ℕ))) (hp * C ((u⁻¹ : Rˣ) : R))
  refine ⟨-(g i.1 ^ (d₀ ^ (i.2 : ℕ)) /ₘ (hp * C ((u⁻¹ : Rˣ) : R))), ?_⟩
  linear_combination this

