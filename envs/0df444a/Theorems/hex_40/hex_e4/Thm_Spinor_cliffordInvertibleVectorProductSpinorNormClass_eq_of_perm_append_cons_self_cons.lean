-- Prove2me | Theorems.hex_40.hex_e4.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_eq_of_perm_append_cons_self_cons
-- name    : Spinor.cliffordInvertibleVectorProductSpinorNormClass_eq_of_perm_append_cons_self_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:56:01.043826+00:00
-- url     : https://prove2.me/theorems/40e41eca-1014-5bd1-9d6d-058ec84d1fe9
-- title:
--   Spinor: clifford Invertible Vector Product Spinor Norm Class eq of perm append cons self cons
-- statement:
--   The Spinor construction uses the clifford Invertible Vector Product Spinor Norm Class eq of perm append cons self cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L375-L386
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L375-L386

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordInvertibleVectorProductSpinorNormClass_eq_of_perm_append_cons_self_cons
    (Q : QuadraticForm R M) {l' : List (InvertibleQuadraticVector Q)}
    (l₁ l₂ : List (InvertibleQuadraticVector Q)) (m : InvertibleQuadraticVector Q)
    (h : l'.Perm (l₁ ++ m :: m :: l₂)) :
    cliffordInvertibleVectorProductSpinorNormClass Q l' =
      cliffordInvertibleVectorProductSpinorNormClass Q (l₁ ++ l₂) := by sorry
