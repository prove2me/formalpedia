-- Prove2me | Theorems.hex_14.hex_dc.Thm_Spinor_hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
-- name    : Spinor.hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:22:34.678145+00:00
-- url     : https://prove2.me/theorems/14dcb755-c783-566e-87b5-5d2292166d75
-- title:
--   Spinor: hyperbolic Isotropic Submodule split Isometry Equiv Of Is Compl
-- statement:
--   The Spinor construction uses the hyperbolic Isotropic Submodule split Isometry Equiv Of Is Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2719-L2738
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2719-L2738

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V} {W : Submodule K V}

theorem Spinor.hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
    [FiniteDimensional K V] [Invertible (2 : K)] {Q : QuadraticForm K V} {W U : Submodule K V}
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W)
    (hsplit : Module.finrank K V = 2 * Module.finrank K W) (hWU : IsCompl W U) :
    hyperbolicIsotropicSubmodule (K := K) (Q := Q) (W := W)
      (QuadraticForm.splitIsometryEquivOfIsCompl (K := K) (Q := Q) (W := W) (U := U)
        hQ hW hsplit hWU) = W := by sorry
