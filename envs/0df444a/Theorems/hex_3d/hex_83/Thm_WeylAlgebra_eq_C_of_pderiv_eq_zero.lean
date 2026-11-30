-- Prove2me | Theorems.hex_3d.hex_83.Thm_WeylAlgebra_eq_C_of_pderiv_eq_zero
-- name    : WeylAlgebra.eq_C_of_pderiv_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:11:38.46445+00:00
-- url     : https://prove2.me/theorems/3d835318-65ad-5b51-8486-e0706d98a14d
-- title:
--   Weyl Algebra: eq C of pderiv eq zero
-- statement:
--   The Weyl Algebra construction uses the eq C of pderiv eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L150-L171
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L150-L171

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}
variable [IsDomain R] [CharZero R]

theorem WeylAlgebra.eq_C_of_pderiv_eq_zero (P : MvPolynomial σ (MvPolynomial σ R))
    (h : ∀ i, pderiv i P = 0) : P = C (P.coeff 0) := by sorry
