-- Prove2me | Theorems.hex_3b.hex_15.Thm_GroundTheory_Automorphic_RightCosetSpace_measurable_mapOfLe
-- name    : GroundTheory.Automorphic.RightCosetSpace.measurable_mapOfLe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:18:58.583686+00:00
-- url     : https://prove2.me/theorems/3b1583cf-95c5-516f-aed6-2898a86a1700
-- title:
--   Right Coset Space: measurable map Of Le
-- statement:
--   The Right Coset Space construction uses the measurable map Of Le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaCentralizer.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaCentralizer.lean#L26-L28

import Mathlib
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G]

theorem GroundTheory.Automorphic.RightCosetSpace.measurable_mapOfLe [MeasurableSpace G] {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) :
    Measurable (mapOfLe h) := by sorry
