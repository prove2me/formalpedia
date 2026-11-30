-- Prove2me | solution 1 for WeylAlgebra.nf_mul_x_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:58:23.684111+00:00
-- url     : https://prove2.me/submissions/f3a5a0a8-274d-4fb1-9f04-5633809fd95e

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
public import Theorems.hex_cb.hex_f7.Thm_WeylAlgebra_nf_monomial
public import Theorems.hex_14.hex_dd.Thm_P2M_WeylAlgebra___mul_x_57d38df5970d
public import Theorems.hex_7b.hex_4e.Thm_P2M_WeylAlgebra_x_commute___c3dacaa68655
public import Theorems.hex_8b.hex_be.Thm_WeylAlgebra_rep_of
public import Theorems.hex_a4.hex_2a.Thm_WeylAlgebra_rep_x_apply
public import Theorems.hex_02.hex_69.Thm_WeylAlgebra_rep_y_apply
attribute [local simp] WeylAlgebra.rep_of
attribute [local simp] WeylAlgebra.rep_x_apply
attribute [local simp] WeylAlgebra.rep_y_apply


attribute [local simp] WeylAlgebra.nf_monomial

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}
namespace WeylAlgebra
theorem _root_.solution (i : σ) (P : MvPolynomial σ (MvPolynomial σ R)) :
    nf P * x R i - x R i * nf P = -nf (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    have e1 : pderiv i (monomial b c) =
        monomial (b - Finsupp.single i 1) (c * ((b i : ℕ) : MvPolynomial σ R)) := pderiv_monomial
    have e2 : pderiv i (monomial b (1 : R)) =
        (b i) • monomial (b - Finsupp.single i 1) (1 : R) := by
      rw [pderiv_monomial, one_mul, ← Nat.cast_smul_eq_nsmul R, smul_monomial, smul_eq_mul,
        mul_one]
    have hc := (x_commute_ι i c).eq
    rw [e1, nf_monomial, nf_monomial, mul_assoc, η_mul_x, e2, map_nsmul, map_mul, map_natCast,
      mul_sub, ← mul_assoc (ι R σ c) (x R i), ← hc, nsmul_eq_mul]
    noncomm_ring
  | add P Q hP hQ =>
    rw [map_add, add_mul, mul_add, map_add, map_add, neg_add, ← hP, ← hQ]
    abel
end WeylAlgebra
