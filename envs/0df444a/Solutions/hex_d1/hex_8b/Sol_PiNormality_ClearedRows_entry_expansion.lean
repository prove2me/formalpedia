-- Prove2me | solution 1 for PiNormality.ClearedRows.entry_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:02:35.843306+00:00
-- url     : https://prove2.me/submissions/3badc139-9617-4a70-a3fa-a19512e33815

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Theorems.hex_bd.hex_bd.Thm_PiNormality_ClearedRows_shift_split
namespace OAI

namespace PiExponent.RowTranslation

open scoped BigOperators
open MvPolynomial

section PolynomialShift
variable {σ R : Type*} [CommSemiring R]



















end PolynomialShift

section FiniteExpansion
variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]









omit [DecidableEq σ] in
theorem shift_monomial_one (c : σ → R) (a : σ →₀ ℕ) :
    shift c (monomial a 1) = ∏ i, (X i + C (c i)) ^ a i := by
  simp only [shift, eval₂Hom_monomial, map_one, one_mul]
  exact a.prod_fintype _ (fun i => pow_zero _)





end FiniteExpansion

section FormalSeriesRow
variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]













end FormalSeriesRow

section FiniteExpansion
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
















end FiniteExpansion

variable {R : Type*} [CommRing R]













end PiExponent.RowTranslation

end OAI
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality PiNormality.ClearedRows
open PiNormality.ClearedRows
open PiNormality.ClearedRows
theorem solution {m : ℕ} (r q : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (j s h : ℕ) (β α : Fin m → ℕ)
    (S : Finset (Fin m →₀ ℕ))
    (hS : ∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ α i) → a ∈ S) :
    entry r (fun i => Polynomial.C (q i) * G i) j s β h α =
      ∑ a ∈ S, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal s,
        ((∏ i, ((a i).choose (β i) : ℂ)) * (∏ i, q i ^ (a i - β i)) *
          (∏ i, G i ^ (a i - β i)).coeff kl.2) *
        ((h.choose kl.1 : ℂ) * centerFactor (fun i => (j : ℂ) * r i) a α) := by
  classical
  have hm : (monomialImage r (fun i => Polynomial.C (q i) * G i) j h α).coeff
      (exponentVector β) = (1 + Polynomial.X) ^ h *
        RowTranslation.shiftCoefficient
          (fun i => Polynomial.C ((j : ℂ) * r i) + Polynomial.C (q i) * G i)
          (exponentVector β) (exponentVector α) := by
    rw [monomialImage, MvPolynomial.coeff_C_mul, RowTranslation.shiftCoefficient,
      RowTranslation.shift_monomial_one]
    simp only [exponentVector_apply, add_comm]
  rw [entry, hm, shift_split _ q G β α S hS, Finset.mul_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro kl _
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_one_add_X_pow]
  ring
