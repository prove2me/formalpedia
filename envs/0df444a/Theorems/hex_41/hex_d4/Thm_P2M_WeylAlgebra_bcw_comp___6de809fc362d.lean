-- Prove2me | Theorems.hex_41.hex_d4.Thm_P2M_WeylAlgebra_bcw_comp___6de809fc362d
-- name    : P2M_WeylAlgebra_bcw_comp___6de809fc362d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:15:30.397008+00:00
-- url     : https://prove2.me/theorems/41d4ec55-aa67-4a84-a4ed-cb359efa3922
-- title:
--   P2 M Weyl Algebra bcw comp   6de809fc362d: P2 M Weyl Algebra bcw comp   6de809fc362d
-- statement:
--   On polynomials in the positions, `bcw hJ` is substitution of `F`.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Construction.lean#L180-L185
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Construction.lean#L180-L185

module
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
public import Definitions.hex_e9.hex_86.Def_DixJac_Construction
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
variable [DecidableEq σ] (F : MvPolynomial.RegularFunction R σ σ)
variable {F}

theorem P2M_WeylAlgebra_bcw_comp___6de809fc362d (hJ : IsUnit F.Jacobian.det) :
    (bcw hJ).comp (ι R σ) = (ι R σ).comp (bind₁ F) := by sorry

alias «WeylAlgebra».«bcw_comp_ι» := P2M_WeylAlgebra_bcw_comp___6de809fc362d
