-- Prove2me | Theorems.hex_43.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_prod_Iic_fin_bd5be753578e
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_prod_Iic_fin_bd5be753578e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:52:20.718402+00:00
-- url     : https://prove2.me/theorems/43b712c7-a516-590a-bc82-130397574db4
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg prod Iic fin bd5be753578e: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg prod Iic fin bd5be753578e
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg prod Iic fin bd5be753578e construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg prod Iic fin bd5be753578e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagRatioTrdeg.lean#L166-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagRatioTrdeg.lean#L166-L174

import Mathlib
import Definitions.hex_ad.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagRatioTrdeg
import Definitions.hex_62.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotAlgIndep
import Definitions.hex_ca.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotIdentity
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_prod_Iic_fin_bd5be753578e {M : Type} [CommMonoid M] {m : ℕ} (f : Fin m → M) (j : Fin m) :
    ∏ a ∈ Finset.Iic j, f a = ∏ r : Fin (j + 1), f ⟨r, by have := r.2; have := j.2; omega⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagRatioTrdeg».«prod_Iic_fin» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_prod_Iic_fin_bd5be753578e
