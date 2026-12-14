-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_1_10_1_p04
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T05:00:27.785191+00:00
-- url     : https://prove2.me/submissions/c8f6d54e-21a6-4c17-b58c-932589d51625

import Definitions.hex_00.hex_d1.Def_RNotes_P2M_PartI_lemma_1_10_1_p01234_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_1_10_1_p04`

Title: Conjugate radical difference, stage 10.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Lemma 1.10.1, p. 45, eq. (1.10.10), minus.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T1RRAnalytic
open Lemma1101P01234Aux
open scoped ComplexConjugate

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T1RRAnalytic
open Lemma1101P01234Aux
open scoped ComplexConjugate
theorem solution (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ((ch1SquareRoot (((1 / ((ch1R ((3 * (Real.log q : ℂ)))) ^ 6)) - ((8 + ((4 * (((eulerF (((q : ℂ) ^ 3))) ^ 2) / ((q : ℂ) * ((eulerF (((q : ℂ) ^ 15))) ^ 2)))) * (Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 3))))) / (ch1R ((3 * (Real.log q : ℂ)))))))) - (ch1SquareRoot (((1 / ((ch1R ((3 * (Real.log q : ℂ)))) ^ 6)) - ((8 + ((4 * (((eulerF (((q : ℂ) ^ 3))) ^ 2) / ((q : ℂ) * ((eulerF (((q : ℂ) ^ 15))) ^ 2)))) * ((Complex.exp ((((2 * (Real.pi :
        ℂ)) * Complex.I) / 3))) ^ 2))) / (ch1R ((3 * (Real.log q : ℂ))))))))) = (-(ch1SquareRoot (((((2 / ((ch1R ((3 * (Real.log q : ℂ)))) ^ 6)) - (16 / (ch1R ((3 * (Real.log q : ℂ)))))) + ((4 * (((eulerF (((q : ℂ) ^ 3))) ^ 2) / ((q : ℂ) * ((eulerF (((q : ℂ) ^ 15))) ^ 2)))) / (ch1R ((3 * (Real.log q : ℂ)))))) - (2 * (ch1SquareRoot ((((((1 / ((ch1R ((3 * (Real.log q : ℂ)))) ^ 6)) - (8 / (ch1R ((3 * (Real.log q : ℂ)))))) ^ 2) + (((1 / ((ch1R ((3 *
        (Real.log q : ℂ)))) ^ 6)) - (8 / (ch1R ((3 * (Real.log q : ℂ)))))) * ((4 * (((eulerF (((q : ℂ) ^ 3))) ^ 2) / ((q : ℂ) * ((eulerF (((q : ℂ) ^ 15))) ^ 2)))) / (ch1R ((3 * (Real.log q : ℂ))))))) + ((16 * ((((eulerF (((q : ℂ) ^ 3))) ^ 2) / ((q : ℂ) * ((eulerF (((q : ℂ) ^ 15))) ^ 2))) ^ 2)) / ((ch1R ((3 * (Real.log q : ℂ)))) ^ 2)))))))))) := by
  have h30 : 0 < q^3 := pow_pos h0 3
  have h31 : q^3 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have h150 : 0 < q^15 := pow_pos h0 15
  have h151 : q^15 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  let v : ℝ := R (q^3)
  let rho : ℝ := E (q^3)^2/(q*E (q^15)^2)
  have hv : 0 < v := by
    rw [show v = R (q^3) from rfl]
    exact R_pos (q^3) h30 h31
  have hrho : 0 < rho := by
    rw [show rho = E (q^3)^2/(q*E (q^15)^2) from rfl]
    exact div_pos (pow_pos (E_pos (q^3) h30 h31) 2)
      (mul_pos h0 (pow_pos (E_pos (q^15) h150 h151) 2))
  let omega : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)
  let A1 : ℂ := 1/(v:ℂ)^6 - (8+4*(rho:ℂ)*omega)/(v:ℂ)
  let A2 : ℂ := 1/(v:ℂ)^6 - (8+4*(rho:ℂ)*omega^2)/(v:ℂ)
  let B : ℂ := 2/(v:ℂ)^6 - 16/(v:ℂ) + 4*(rho:ℂ)/(v:ℂ)
  have hconj : A2 = conj A1 := conj_eq v rho
  have him : A1.im < 0 := im_neg v rho hv hrho
  have hsum : A1 + A2 = B := sum_eq v rho hv
  have hprod : A1*A2 = (1/(v:ℂ)^6 - 8/(v:ℂ))^2 +
      (1/(v:ℂ)^6 - 8/(v:ℂ))*(4*(rho:ℂ)/(v:ℂ)) + 16*(rho:ℂ)^2/(v:ℂ)^2 :=
    prod_eq v rho hv
  rw [v_bridge q h0 h1, rho_bridge q h0 h1]
  change ch1SquareRoot A1 - ch1SquareRoot A2 =
    -ch1SquareRoot (B - 2*ch1SquareRoot ((1/(v:ℂ)^6 - 8/(v:ℂ))^2 +
      (1/(v:ℂ)^6 - 8/(v:ℂ))*(4*(rho:ℂ)/(v:ℂ)) + 16*(rho:ℂ)^2/(v:ℂ)^2))
  rw [← hsum, ← hprod, hconj]
  exact principalDifference A1 him

