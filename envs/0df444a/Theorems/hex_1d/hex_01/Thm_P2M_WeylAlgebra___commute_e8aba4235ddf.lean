-- Prove2me | Theorems.hex_1d.hex_01.Thm_P2M_WeylAlgebra___commute_e8aba4235ddf
-- name    : P2M_WeylAlgebra___commute_e8aba4235ddf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:03:50.552377+00:00
-- url     : https://prove2.me/theorems/1d01840b-3c56-5612-b15e-d9ede1af6a87
-- title:
--   P2 M Weyl Algebra   commute e8aba4235ddf: P2 M Weyl Algebra   commute e8aba4235ddf
-- statement:
--   The P2 M Weyl Algebra   commute e8aba4235ddf construction uses the P2 M Weyl Algebra   commute e8aba4235ddf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L116-L117
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L116-L117

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable (R : Type*) [CommRing R] {σ : Type*}
variable {R}
variable (R σ)
variable {R σ}

theorem P2M_WeylAlgebra___commute_e8aba4235ddf (p q : MvPolynomial σ R) : Commute (η R σ p) (η R σ q) := by sorry

alias «WeylAlgebra».«η_commute» := P2M_WeylAlgebra___commute_e8aba4235ddf
