-- Prove2me | Theorems.hex_0d.hex_3d.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_append_append_self_append
-- name    : Spinor.cliffordInvertibleVectorProductSpinorNormClass_append_append_self_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:55:46.137244+00:00
-- url     : https://prove2.me/theorems/0d3dab2d-96f7-51de-8c46-7e170a96c5c7
-- title:
--   Spinor: clifford Invertible Vector Product Spinor Norm Class append append self append
-- statement:
--   The Spinor construction uses the clifford Invertible Vector Product Spinor Norm Class append append self append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L330-L352
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L330-L352

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordInvertibleVectorProductSpinorNormClass_append_append_self_append
    (Q : QuadraticForm R M) (l₁ l l₂ : List (InvertibleQuadraticVector Q)) :
    cliffordInvertibleVectorProductSpinorNormClass Q (l₁ ++ l ++ l ++ l₂) =
      cliffordInvertibleVectorProductSpinorNormClass Q (l₁ ++ l₂) := by sorry
