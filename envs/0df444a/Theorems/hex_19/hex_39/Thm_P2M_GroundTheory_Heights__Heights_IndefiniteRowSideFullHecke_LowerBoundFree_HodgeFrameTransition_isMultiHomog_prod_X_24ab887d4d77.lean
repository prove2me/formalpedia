-- Prove2me | Theorems.hex_19.hex_39.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_HodgeFrameTransition_isMultiHomog_prod_X_24ab887d4d77
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_HodgeFrameTransition_isMultiHomog_prod_X_24ab887d4d77
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:10:31.159425+00:00
-- url     : https://prove2.me/theorems/19394fdf-7dbc-52c9-939f-b4e5ba8aa4f6
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free Hodge Frame Transition is Multi Homog prod X 24ab887d4d77: P2 M Ground Theory Heights  Heights Indefinite Row Side F
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free Hodge Frame Transition is Multi Homog prod X 24ab887d4d77 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free Hodge Frame Transition is Multi Homog prod X 24ab887d4d77 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHodgeFrameTransition.lean#L42-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHodgeFrameTransition.lean#L42-L59

import Mathlib
import Definitions.hex_c4.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFibreSteps
import Definitions.hex_a4.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFrameTransition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.HodgeFrameTransition
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_HodgeFrameTransition_isMultiHomog_prod_X_24ab887d4d77 (c : (k : K) → ι k) :
    IsMultiHomog (∏ k, (X ⟨k, c k⟩ : MRing ι)) (fun _ => 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«LowerBoundFree».«HodgeFrameTransition».«isMultiHomog_prod_X» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_HodgeFrameTransition_isMultiHomog_prod_X_24ab887d4d77
