-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_1_1_11_p01
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:55.153123+00:00
-- url     : https://prove2.me/submissions/ca3aee9f-ea59-4ba8-9118-ccd8d69863bc

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_d0.hex_74.Def_RNotes_PartI_Chapter02_RRQuinticProduct
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_1_1_11_p01`

Title: Fifth-power reciprocal Rogers–Ramanujan identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Equation 1.1.11, p. 11, eq. (1.1.11).
Follows from: `RNotes.PartI.Chapter02.RRQuinticProduct.rr_quintic_product`. rr_quintic_product is 1/(r^5 U(r^5)^5) - r^5 U(r^5)^5 = 11 + f(-r^5)^6/(r^5 f(-r^25)^6), i.e. 1/R^5 - 11 - R^5 = f(-q)^6/(q f(-q^5)^6) with q=r^5 and R(q)^5 = r^5 U(r^5)^5. Confidence medium-high (ch1R not vendored; read from node text). The real-variable version RNotes.PartI.Chapter02.T1RRAnalytic.rr_fifth_real (0<q<1) is a corollary-level variant.
Difference: the rnote theorem is stated in the fifth-root variable `r` (`‖r‖ < 1`, `r ≠ 0`); take `r = Complex.exp (t / 5)`, so `r ^ 5 = Complex.exp t` and `r ≠ 0` is automatic, `‖r‖ < 1` follows from `t.re < 0`
Difference: rnote writes `(r^5) * U (r^5)^5` for `R^5` (`U` is the product ratio without the factor `q^(1/5)`), and moves 11 to the right: `1/w - w = 11 + ...`; the node writes `1/R^5 - 11 - R^5 = ...`; these are the same equation rearranged
Difference: rnote right-hand side `eulerFunction (r^5)^6 / (r^5 * eulerFunction (r^25)^6)` versus node `eulerF (exp t)^6 / (exp t * eulerF ((exp t)^5)^6)`; equal under `r^5 = exp t`, `r^25 = (exp t)^5`
Difference: platform `eulerF` versus rnote `RNotes.eulerFunction`; same product after unfolding
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (t : ℂ) (ht : t.re < 0) :
    (((1 / ((ch1R (t)) ^ 5)) - 11) - ((ch1R (t)) ^ 5)) = (((eulerF ((Complex.exp (t)))) ^ 6) / ((Complex.exp (t)) * ((eulerF (((Complex.exp (t)) ^ 5))) ^ 6))) := by
  let r : ℂ := Complex.exp (t / 5)
  have hr : ‖r‖ < 1 := by
    dsimp [r]
    rw [Complex.norm_exp]
    apply Real.exp_lt_one_iff.mpr
    rw [show t / 5 = t * (1 / 5 : ℂ) by ring, Complex.mul_re]
    norm_num [Complex.div_re, Complex.div_im]
    linarith
  have hr0 : r ≠ 0 := Complex.exp_ne_zero _
  have hr5 : r ^ 5 = Complex.exp t := by
    dsimp [r]
    rw [← Complex.exp_nat_mul]
    congr 1 <;> push_cast <;> ring
  have hexp (k : ℕ) : Complex.exp ((k : ℂ) * t) = Complex.exp t ^ k := by
    rw [← Complex.exp_nat_mul]
  have hR : ch1R t =
      r * RNotes.PartI.Chapter01.Entry_1_3_1_Products.U (Complex.exp t) := by
    unfold ch1R RNotes.PartI.Chapter01.Entry_1_3_1_Products.U
      RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct
    rw [show Complex.exp (5 * t) = Complex.exp t ^ 5 from hexp 5,
      show Complex.exp (4 * t) = Complex.exp t ^ 4 from hexp 4,
      show Complex.exp (2 * t) = Complex.exp t ^ 2 from hexp 2,
      show Complex.exp (3 * t) = Complex.exp t ^ 3 from hexp 3]
    simp only [pow_one]
    change r * (qPochInf (Complex.exp t) (Complex.exp t ^ 5) *
      qPochInf (Complex.exp t ^ 4) (Complex.exp t ^ 5)) /
      (qPochInf (Complex.exp t ^ 2) (Complex.exp t ^ 5) *
        qPochInf (Complex.exp t ^ 3) (Complex.exp t ^ 5)) = _
    rw [mul_div_assoc]
    rfl
  have h := RNotes.PartI.Chapter02.RRQuinticProduct.rr_quintic_product_mul_pow r hr hr0
  have h25 : r ^ 25 = (r ^ 5) ^ 5 := by rw [← pow_mul]
  rw [h25, hr5, ← hR] at h
  have hE (w : ℂ) : RNotes.eulerFunction w = eulerF w := by rfl
  rw [hE, hE] at h
  linear_combination h
