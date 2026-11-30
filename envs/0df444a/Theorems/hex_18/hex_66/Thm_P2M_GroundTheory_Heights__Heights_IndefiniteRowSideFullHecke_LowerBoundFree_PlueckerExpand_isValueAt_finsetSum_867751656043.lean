-- Prove2me | Theorems.hex_18.hex_66.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_PlueckerExpand_isValueAt_finsetSum_867751656043
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_PlueckerExpand_isValueAt_finsetSum_867751656043
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:10:30.169361+00:00
-- url     : https://prove2.me/theorems/18661b36-fb4c-50d3-a17a-1b3641a846b6
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free Pluecker Expand is Value At finset Sum 867751656043: P2 M Ground Theory Heights  Heights Indefinite Row Side Full He
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free Pluecker Expand is Value At finset Sum 867751656043 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free Pluecker Expand is Value At finset Sum 867751656043 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PPlueckerExpand.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PPlueckerExpand.lean#L20-L28

import Mathlib
import Definitions.hex_c4.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFibreSteps
import Definitions.hex_e4.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PPlueckerExpand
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
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.PlueckerExpand
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_PlueckerExpand_isValueAt_finsetSum_867751656043 {α : Type} (y : (Σ k, ι k) → Ω) (z : (Σ k, ι k) → ℂ) (s : Finset α)
    (f : α → Ω) (v : α → ℂ) (h : ∀ i, IsValueAt y (f i) z (v i)) :
    IsValueAt y (∑ i ∈ s, f i) z (∑ i ∈ s, v i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«LowerBoundFree».«PlueckerExpand».«isValueAt_finsetSum» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_PlueckerExpand_isValueAt_finsetSum_867751656043
