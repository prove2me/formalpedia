-- Prove2me | Theorems.hex_18.hex_14.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lift_extOne_map
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.lift_extOne_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:33:03.326229+00:00
-- url     : https://prove2.me/theorems/1814f0a9-f1e9-55eb-80c5-bab48d664c60
-- title:
--   Standard Monomial Space: lift ext One map
-- statement:
--   The Standard Monomial Space construction uses the lift ext One map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1667-L1670
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1667-L1670

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.lift_extOne_map {n : ℕ} {P P' : Type} [CommRing P] [CommRing P'] (g : P →+* P') (J : Finset (Fin n)) :
    g (extOne J) = extOne J := by sorry
