-- Prove2me | Theorems.hex_00.hex_3f.Thm_GlobalTheory_T_isLocallyNoetherian_of_isQProjOver_noetherian
-- name    : GlobalTheory.T.isLocallyNoetherian_of_isQProjOver_noetherian
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:28:53.838919+00:00
-- url     : https://prove2.me/theorems/003f7432-2998-575b-8d58-2589d294cf93
-- title:
--   T: is Locally Noetherian of is QProj Over noetherian
-- statement:
--   The T construction uses the is Locally Noetherian of is QProj Over noetherian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyNoetherianOfIsQProjOverNoethStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyNoetherianOfIsQProjOverNoethStatement.lean#L7-L8

import Mathlib
import Definitions.hex_13.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyNoetherianOfIsQProjOverNoeth
import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_7f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyNoetherianOfIsQProjOverNoethStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isLocallyNoetherian_of_isQProjOver_noetherian : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (X : Scheme.{0}) (f : X ⟶ Sp R), IsQProjOver f → IsLocallyNoetherian X := by sorry
