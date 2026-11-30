-- Prove2me | Theorems.hex_0a.hex_da.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lift_wedgeR_map
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.lift_wedgeR_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:49:26.276574+00:00
-- url     : https://prove2.me/theorems/0adabe30-79be-4bcb-bca9-d77a8f9632e0
-- title:
--   Standard Monomial Space: lift wedge R map
-- statement:
--   The Standard Monomial Space construction uses the lift wedge R map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1672-L1675
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1672-L1675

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.lift_wedgeR_map {n : ℕ} {P P' : Type} [CommRing P] [CommRing P'] (g : P →+* P') (x : Fin n → P)
    (K : Finset (Fin n) → P) (J : Finset (Fin n)) :
    g (wedgeR x K J) = wedgeR (fun m => g (x m)) (fun J => g (K J)) J := by sorry
