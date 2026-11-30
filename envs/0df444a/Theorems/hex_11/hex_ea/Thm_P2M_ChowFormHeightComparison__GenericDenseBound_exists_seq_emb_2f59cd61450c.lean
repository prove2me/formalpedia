-- Prove2me | Theorems.hex_11.hex_ea.Thm_P2M_ChowFormHeightComparison__GenericDenseBound_exists_seq_emb_2f59cd61450c
-- name    : P2M_ChowFormHeightComparison__GenericDenseBound_exists_seq_emb_2f59cd61450c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:23:45.809917+00:00
-- url     : https://prove2.me/theorems/11eaa2ba-dde5-5c96-9ed9-f8042db7a68c
-- title:
--   P2 M Chow Form Height Comparison  Generic Dense Bound exists seq emb 2f59cd61450c: P2 M Chow Form Height Comparison  Generic Dense Bound exists seq emb 2f59cd61450c
-- statement:
--   The P2 M Chow Form Height Comparison  Generic Dense Bound exists seq emb 2f59cd61450c construction uses the P2 M Chow Form Height Comparison  Generic Dense Bound exists seq emb 2f59cd61450c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ContinuousAeval.lean#L88-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ContinuousAeval.lean#L88-L130

import Mathlib
import Definitions.hex_0d.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatPrimeDense
import Definitions.hex_4e.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFiniteSeparatingModel
import Definitions.hex_1d.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsNear
import Definitions.hex_56.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsBounded
import Definitions.hex_7f.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolyNonvanishDense
import Definitions.hex_e0.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNoetherProjection
import Definitions.hex_05.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsLiftToZeros
import Definitions.hex_6d.hex_21.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ContinuousAeval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology NumberField
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.GenericDenseBound

theorem P2M_ChowFormHeightComparison__GenericDenseBound_exists_seq_emb_2f59cd61450c {B Ω : Type} [CommRing B] [IsDomain B] [Algebra.FiniteType ℤ B] [Field Ω] [CharZero Ω]
    [Algebra B Ω] [IsFractionRing B Ω] (x : B →+* ℂ) :
    ∃ ρ : ℕ → Ω →+* ℂ, ∀ b : B, Tendsto (fun m => ρ m (algebraMap B Ω b)) atTop (𝓝 (x b)) := by sorry

alias «ChowFormHeightComparison₂».«GenericDenseBound».«exists_seq_emb» := P2M_ChowFormHeightComparison__GenericDenseBound_exists_seq_emb_2f59cd61450c
