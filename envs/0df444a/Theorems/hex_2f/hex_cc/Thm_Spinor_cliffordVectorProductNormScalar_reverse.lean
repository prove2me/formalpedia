-- Prove2me | Theorems.hex_2f.hex_cc.Thm_Spinor_cliffordVectorProductNormScalar_reverse
-- name    : Spinor.cliffordVectorProductNormScalar_reverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:54:36.80485+00:00
-- url     : https://prove2.me/theorems/2fcc8f20-084f-5d5e-84a4-5c8aa5c5a312
-- title:
--   Spinor: clifford Vector Product Norm Scalar reverse
-- statement:
--   The Spinor construction uses the clifford Vector Product Norm Scalar reverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L93-L95
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L93-L95

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordVectorProductNormScalar_reverse (Q : QuadraticForm R M) (l : List M) :
    cliffordVectorProductNormScalar Q l.reverse = cliffordVectorProductNormScalar Q l := by sorry
