-- Prove2me | Theorems.hex_07.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_isMultiHomog_C_03191aeadb0b
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_isMultiHomog_C_03191aeadb0b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:54:59.990162+00:00
-- url     : https://prove2.me/theorems/076b1a36-bebf-5dc0-ab68-ee8402a1b8b1
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free is Multi Homog C 03191aeadb0b: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free i
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free is Multi Homog C 03191aeadb0b construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free is Multi Homog C 03191aeadb0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/IsMultiHomogChartMonomial.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/IsMultiHomogChartMonomial.lean#L19-L26

import Mathlib
import Definitions.hex_2b.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_IsVerticalCartier
import Definitions.hex_4f.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithModel
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_26.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_IsMultiHomogChartMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
variable {κ : Type} [Fintype κ] {ι : κ → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_isMultiHomog_C_03191aeadb0b (c : ℤ) : IsMultiHomog (C c : MRing ι) 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«LowerBoundFree».«isMultiHomog_C» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_isMultiHomog_C_03191aeadb0b
