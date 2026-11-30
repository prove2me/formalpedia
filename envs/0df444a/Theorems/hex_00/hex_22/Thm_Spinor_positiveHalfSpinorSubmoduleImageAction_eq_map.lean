-- Prove2me | Theorems.hex_00.hex_22.Thm_Spinor_positiveHalfSpinorSubmoduleImageAction_eq_map
-- name    : Spinor.positiveHalfSpinorSubmoduleImageAction_eq_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:35:05.022963+00:00
-- url     : https://prove2.me/theorems/0022691e-2676-54cc-a385-49777bb03f23
-- title:
--   Spinor: positive Half Spinor Submodule Image Action eq map
-- statement:
--   The Spinor construction uses the positive Half Spinor Submodule Image Action eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2474-L2483
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2474-L2483

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]

theorem Spinor.positiveHalfSpinorSubmoduleImageAction_eq_map (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (g : MonoidHom.range (spinIsometryRepresentation (Q := Q)))
    (x : spinGroup Q) (hx : spinIsometryRepresentation (Q := Q) x = g)
    (L : Submodule K (positiveHalfSpinorModule (K := K) Q)) :
    positiveHalfSpinorSubmoduleImageAction (K := K) Q hQ hsplit g L =
      L.map (positiveHalfSpinRepresentation (K := K) Q hQ hsplit x) := by sorry
