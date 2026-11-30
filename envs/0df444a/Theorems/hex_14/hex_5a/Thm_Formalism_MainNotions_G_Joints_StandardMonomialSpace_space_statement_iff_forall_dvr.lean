-- Prove2me | Theorems.hex_14.hex_5a.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_space_statement_iff_forall_dvr
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.space_statement_iff_forall_dvr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:46:05.636168+00:00
-- url     : https://prove2.me/theorems/145a58cc-4570-53c4-980b-da4cbd085b77
-- title:
--   Standard Monomial Space: space statement iff forall dvr
-- statement:
--   The Standard Monomial Space construction uses the space statement iff forall dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1833-L1835
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1833-L1835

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
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.space_statement_iff_forall_dvr (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.SelectionLemmas.NestedTypeBound D ↔
    ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (_S : UniformizedDVR p O),
      SpaceStatementAtRing O := by sorry
