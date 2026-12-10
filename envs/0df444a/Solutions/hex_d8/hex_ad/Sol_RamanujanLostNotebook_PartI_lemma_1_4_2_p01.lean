-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_1_4_2_p01
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:34:18.343122+00:00
-- url     : https://prove2.me/submissions/36e59124-c5e7-40f1-8f27-be95afddfee1

import Definitions.hex_c8.hex_3c.Def_RNotes_PartI_Chapter01_ThirdIdentityAlgebra
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_1_4_2_p01`

Title: Five-factor cyclotomic quadratic product.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Lemma 1.4.2, p. 22, unnumbered.
Follows from: only in part, from `RNotes.PartI.Chapter01.ThirdIdentityAlgebra.primitive_fifth_linear_product`. The node's product is not stated in rnote, but its mechanism is this lemma: with alpha=(1-sqrt 5)/2 one has 1+alpha X+X^2=(1-zeta X)(1-zeta^{-1}X) (zeta=exp(2 pi i/5)), so the product over j of the five rotated factors is (prod_j (1-zeta^j x))^2 = (1-x^5)^2, x=exp(t/5)^n, x^5=q^n. rnote supplies the fifth-root orbit identity prod_{j<5}(1-z^j x)=1-x^5 only.
Confidence medium (derivation is mine; no rnote theorem has the quadratic form).
Difference: rnote states only the linear orbit identity `∏ j ∈ Finset.range 5, (1 - z^j * x) = 1 - x^5` for a primitive fifth root `z`; the node's quadratic factors `1 + alpha ζ^(nj) r^n + ζ^(2nj) r^(2n)` with `alpha = (1 - √5)/2` are not stated
Difference: to get the node, one must (i) prove `1 + alpha X + X^2 = (1 - ζ X)(1 - ζ^4 X)` with `alpha = -(ζ + ζ^4)` (needs `ζ + ζ^4 = (√5 - 1)/2`, not in rnote Chapter01), (ii) reindex `j -> n j` mod 5 (`5 ∤ n`), and (iii) apply the rnote lemma at `x = exp(t/5)^n` with `x^5 = (exp t)^n`
Difference: node hypotheses `t.re < 0`, `0 < n`, `¬ 5 ∣ n` have no counterpart in rnote (the rnote lemma is pure algebra over a domain)
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (t : ℂ) (ht : t.re < 0) (n : ℕ) (hn : 0 < n) (h5 : ¬ 5 ∣ n) :
    (∏ j ∈ Finset.range 5, (1 + (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5)) ^ (n * j) * (Complex.exp (t / 5)) ^ n + (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5)) ^ (2 * n * j) * (Complex.exp (t / 5)) ^ (2 * n))) = (1 - (Complex.exp t) ^ n) ^ 2 := by
  let z : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5)
  let w : ℂ := z ^ n
  let x : ℂ := (Complex.exp (t / 5)) ^ n
  let A : ℂ := (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)
  have hz : IsPrimitiveRoot z 5 := by
    simpa [z] using Complex.isPrimitiveRoot_exp 5 (by decide)
  have hcop : n.Coprime 5 := by
    exact ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5).symm
  have hw : IsPrimitiveRoot w 5 := hz.pow_of_coprime n hcop
  have hcycl : 1 + w + w^2 + w^3 + w^4 = 0 := by
    simpa [Finset.sum_range_succ] using hw.geom_sum_eq_zero (by norm_num : 1 < (5 : ℕ))
  have hsum : (w + w^4) + (w^2 + w^3) = -1 := by
    linear_combination hcycl
  have hprod : (w + w^4) * (w^2 + w^3) = -1 := by
    linear_combination (w^3-w+1)*hcycl
  have hAr : ((1 - Real.sqrt 5) / 2)^2 - ((1 - Real.sqrt 5) / 2) - 1 = 0 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have hA : A^2 - A - 1 = 0 := by
    dsimp [A]
    exact_mod_cast hAr
  have hpair : (A + (w+w^4)) * (A + (w^2+w^3)) = 0 := by
    linear_combination hA + A*hsum + hprod
  have hfactor (u v : ℂ) (huv : u*v = 1) (hu : u^5 = 1)
      (hv : v^5 = 1) (ha : A + (u+v) = 0) :
      (∏ j ∈ Finset.range 5, (1 + A * w^j * x + (w^j)^2 * x^2)) =
        (1-x^5)^2 := by
    calc
      _ = ∏ j ∈ Finset.range 5, ((1-w^j*(u*x))*(1-w^j*(v*x))) := by
        apply Finset.prod_congr rfl
        intro j hj
        linear_combination (w^j*x)*ha - (w^j)^2*x^2*huv
      _ = _ := by
        rw [Finset.prod_mul_distrib,
          RNotes.PartI.Chapter01.ThirdIdentityAlgebra.primitive_fifth_linear_product w (u*x) hw,
          RNotes.PartI.Chapter01.ThirdIdentityAlgebra.primitive_fifth_linear_product w (v*x) hw]
        simp [mul_pow, hu, hv, pow_two]
  have hp (k : ℕ) : (w^k)^5 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow]
  have hmain : (∏ j ∈ Finset.range 5, (1 + A * w^j * x + (w^j)^2 * x^2)) =
      (1-x^5)^2 := by
    rcases mul_eq_zero.mp hpair with hleft | hright
    · apply hfactor w (w^4) _ hw.pow_eq_one (hp 4) hleft
      calc
        w * w^4 = w^5 := by ring
        _ = 1 := hw.pow_eq_one
    · apply hfactor (w^2) (w^3) _ (hp 2) (hp 3) hright
      calc
        w^2 * w^3 = w^5 := by ring
        _ = 1 := hw.pow_eq_one
  have hx : x^5 = (Complex.exp t)^n := by
    dsimp [x]
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← Complex.exp_nat_mul]
    congr 2
    ring
  rw [hx] at hmain
  convert hmain using 1
  apply Finset.prod_congr rfl
  intro j hj
  dsimp [A, w, x, z]
  simp only [← pow_mul]
  rw [show n*j*2 = 2*n*j by ring, show n*2 = 2*n by ring]
