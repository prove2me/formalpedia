-- Prove2me | Theorems.hex_30.hex_38.Thm_WeylAlgebra_mkAlgHom_rel
-- name    : WeylAlgebra.mkAlgHom_rel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:04:10.744844+00:00
-- url     : https://prove2.me/theorems/3038e59e-43a6-46ae-ace0-d9e5b2f029c0
-- title:
--   Weyl Algebra: mk Alg Hom rel
-- statement:
--   The Weyl Algebra construction uses the mk Alg Hom rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Defs.lean#L113-L115
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Defs.lean#L113-L115

module
public import Mathlib
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
set_option autoImplicit false
@[expose] public section
public section
open WeylAlgebra
variable (R : Type*) [CommRing R] (σ : Type*)
variable {R σ}

theorem WeylAlgebra.mkAlgHom_rel {x y : FreeAlgebra R (σ ⊕ σ)} (h : Rel R σ x y) :
    mkAlgHom R σ x = mkAlgHom R σ y := by sorry
