-- Prove2me | Theorems.hex_17.hex_aa.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_cons
-- name    : Spinor.cliffordInvertibleVectorProductNormUnit_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:54:48.566258+00:00
-- url     : https://prove2.me/theorems/17aa640f-fdf3-50db-9712-4ca4f43200ce
-- title:
--   Spinor: clifford Invertible Vector Product Norm Unit cons
-- statement:
--   The Spinor construction uses the clifford Invertible Vector Product Norm Unit cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L162-L166
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L162-L166

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordInvertibleVectorProductNormUnit_cons (Q : QuadraticForm R M)
    (m : InvertibleQuadraticVector Q) (l : List (InvertibleQuadraticVector Q)) :
    cliffordInvertibleVectorProductNormUnit Q (m :: l) =
      cliffordInvertibleVectorNormUnit Q m *
        cliffordInvertibleVectorProductNormUnit Q l := by sorry

attribute [defeq] Spinor.cliffordInvertibleVectorProductNormUnit_cons
