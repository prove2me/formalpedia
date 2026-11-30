-- Prove2me | Theorems.hex_32.hex_44.Thm_Spinor_complexSumSquares_prod_comp_sumArrowLequivProdArrow
-- name    : Spinor.complexSumSquares_prod_comp_sumArrowLequivProdArrow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:35:45.156972+00:00
-- url     : https://prove2.me/theorems/3244bf60-4de3-5642-87fd-45a79491c802
-- title:
--   Spinor: complex Sum Squares prod comp sum Arrow Lequiv Prod Arrow
-- statement:
--   The Spinor construction uses the complex Sum Squares prod comp sum Arrow Lequiv Prod Arrow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ComplexClassification.lean#L38-L44
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ComplexClassification.lean#L38-L44

import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Pi
import Definitions.hex_6a.hex_3c.Def_Spinor_ComplexClassification
set_option autoImplicit false
open QuadraticMap
open Spinor
noncomputable section

theorem Spinor.complexSumSquares_prod_comp_sumArrowLequivProdArrow
    (ι κ : Type*) [Fintype ι] [Fintype κ] :
    (((complexSumSquares ι).prod (complexSumSquares κ)).comp
        (LinearEquiv.sumArrowLequivProdArrow ι κ ℂ ℂ)) =
      complexSumSquares (ι ⊕ κ) := by sorry
