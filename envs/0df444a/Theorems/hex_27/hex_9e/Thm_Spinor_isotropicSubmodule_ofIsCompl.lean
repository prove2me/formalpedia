-- Prove2me | Theorems.hex_27.hex_9e.Thm_Spinor_isotropicSubmodule_ofIsCompl
-- name    : Spinor.isotropicSubmodule_ofIsCompl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:29:05.558652+00:00
-- url     : https://prove2.me/theorems/279e39b2-b479-5fbc-b683-431d2ce3968a
-- title:
--   Spinor: isotropic Submodule of Is Compl
-- statement:
--   The Spinor construction uses the isotropic Submodule of Is Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1867-L1873
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1867-L1873

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]

theorem Spinor.isotropicSubmodule_ofIsCompl
    {W U : Submodule K V} (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W)
    (hsplit : Module.finrank K V = 2 * Module.finrank K W) (hWU : IsCompl W U) :
    (HyperbolicPresentation.ofIsCompl (K := K) (Q := Q) (W := W) (U := U)
      hQ hW hsplit hWU).isotropicSubmodule = W := by sorry
