-- Prove2me | Theorems.hex_03.hex_e4.Thm_UpperTheory_V_Loc_SpFlag_isUnit_dd
-- name    : UpperTheory.V.Loc.SpFlag.isUnit_dd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:56:05.596098+00:00
-- url     : https://prove2.me/theorems/03e41177-66fb-5fd0-bb4c-07dd09543ab3
-- title:
--   Sp Flag: is Unit dd
-- statement:
--   The Sp Flag construction uses the is Unit dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpFlag.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpFlag.lean#L57-L60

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

theorem UpperTheory.V.Loc.SpFlag.isUnit_dd {c : Fin 4 → R} (hd : ∀ i j, i ≠ j → IsUnit (c i - c j)) (i : Fin 4) : IsUnit (dd c i) := by sorry
