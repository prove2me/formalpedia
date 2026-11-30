-- Prove2me | Theorems.hex_16.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameNormLocal_gramAt_eq_of_frame_e64137ff8976
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameNormLocal_gramAt_eq_of_frame_e64137ff8976
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:54:10.716316+00:00
-- url     : https://prove2.me/theorems/16b7dca5-3a5b-518b-8a0c-d37b8edb3292
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Mu Frame Norm Local gram At eq of frame e64137ff8976: P2 M Ground Theory Heights  Heights Nine Statements Mu Frame Norm Local gram At eq of frame e6
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Mu Frame Norm Local gram At eq of frame e64137ff8976 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Mu Frame Norm Local gram At eq of frame e64137ff8976 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/GramAtLocalLog.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/GramAtLocalLog.lean#L65-L75

import Mathlib
import Definitions.hex_76.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_GramDetSandwich
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_12.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_SplitModelToPlaceModel
import Definitions.hex_47.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound
import Definitions.hex_d9.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_GramAtLocalLog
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
open scoped Matrix ComplexOrder
open GroundTheory.Heights₂.Heights.NineStatements.MuFrameNormLocal
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {E : Type} [AddCommGroup E] [Module Ω E] {N : ℕ} {y : (Σ k, ι k) → Ω}
  {W : ChartBundle ℤ (segreCoord y) N E} {Xo : Set ((Σ k, ι k) → ℂ)}
  {P : Ideal (MRing ι)} {n nc : ℕ} {Bd : Set ((Σ k, ι k) → ℂ)} {χ : Fin nc → SncChart P n Bd}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameNormLocal_gramAt_eq_of_frame_e64137ff8976 (hA : HermMetric y W Xo χ) (hXo : Xo ⊆ mcPts (mCoordIdeal y))
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ Xo) {l : Fin hA.m}
    (hd : InFrameDomain y (hA.chart l) (hA.fr l) z) {b : Fin N → E}
    {S : Matrix (Fin N) (Fin N) Ω} (hS : ∀ p q, IndefiniteRowSideFullHecke.LowerBoundFree.RegularAt y (S p q) z)
    (hb : ∀ q, b q = ∑ p, S p q • hA.b l p) :
    LowerBoundFree.gramAt hA b z = (HermMetricEq.valM y S z)ᴴ * hA.gram l z * HermMetricEq.valM y S z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«MuFrameNormLocal».«gramAt_eq_of_frame» := P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameNormLocal_gramAt_eq_of_frame_e64137ff8976
