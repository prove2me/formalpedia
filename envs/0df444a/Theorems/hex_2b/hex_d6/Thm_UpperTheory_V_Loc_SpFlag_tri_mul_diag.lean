-- Prove2me | Theorems.hex_2b.hex_d6.Thm_UpperTheory_V_Loc_SpFlag_tri_mul_diag
-- name    : UpperTheory.V.Loc.SpFlag.tri_mul_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:51:23.262764+00:00
-- url     : https://prove2.me/theorems/2bd681a5-6931-5c51-9990-653076ffa54e
-- title:
--   Sp Flag: tri mul diag
-- statement:
--   The Sp Flag construction uses the tri mul diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpFlag.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpFlag.lean#L46-L53

import Definitions.hex_bc.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsFirstOrderDeformationOfRZero
import Definitions.hex_01.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.HV UpperTheory.V.Base IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.SpFlag
open Polynomial
variable {R E : Type} [CommRing R] [CommRing E]

theorem UpperTheory.V.Loc.SpFlag.tri_mul_diag {A B : M4 R} (hA : A.BlockTriangular id) (hB : B.BlockTriangular id) (i : Fin 4) :
    (A * B) i i = A i i * B i i := by sorry
