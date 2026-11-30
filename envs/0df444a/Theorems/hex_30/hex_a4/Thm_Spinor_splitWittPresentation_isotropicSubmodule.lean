-- Prove2me | Theorems.hex_30.hex_a4.Thm_Spinor_splitWittPresentation_isotropicSubmodule
-- name    : Spinor.splitWittPresentation_isotropicSubmodule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:29:41.71817+00:00
-- url     : https://prove2.me/theorems/30a477d5-ad2b-5301-9e9f-bd1bde27c82b
-- title:
--   Spinor: split Witt Presentation isotropic Submodule
-- statement:
--   The Spinor construction uses the split Witt Presentation isotropic Submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1875-L1882
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1875-L1882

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

theorem Spinor.splitWittPresentation_isotropicSubmodule (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    (splitWittPresentation (K := K) Q hQ hsplit).isotropicSubmodule = Q.wittSubspace := by sorry
