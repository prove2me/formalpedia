-- Prove2me | Theorems.hex_1f.hex_9e.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_append
-- name    : Spinor.cliffordInvertibleVectorProductNormUnit_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:54:49.90401+00:00
-- url     : https://prove2.me/theorems/1f9ed1e5-fb7e-50f9-89db-5c7abb606921
-- title:
--   Spinor: clifford Invertible Vector Product Norm Unit append
-- statement:
--   The Spinor construction uses the clifford Invertible Vector Product Norm Unit append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L169-L174
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L169-L174

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordInvertibleVectorProductNormUnit_append (Q : QuadraticForm R M)
    (l₁ l₂ : List (InvertibleQuadraticVector Q)) :
    cliffordInvertibleVectorProductNormUnit Q (l₁ ++ l₂) =
      cliffordInvertibleVectorProductNormUnit Q l₁ *
        cliffordInvertibleVectorProductNormUnit Q l₂ := by sorry
