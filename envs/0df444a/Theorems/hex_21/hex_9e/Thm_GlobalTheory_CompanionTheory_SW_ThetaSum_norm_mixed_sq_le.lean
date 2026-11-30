-- Prove2me | Theorems.hex_21.hex_9e.Thm_GlobalTheory_CompanionTheory_SW_ThetaSum_norm_mixed_sq_le
-- name    : GlobalTheory.CompanionTheory.SW.ThetaSum.norm_mixed_sq_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:15:02.338769+00:00
-- url     : https://prove2.me/theorems/219e57b7-13d5-5ac3-8860-541a5e726aee
-- title:
--   Theta Sum: norm mixed sq le
-- statement:
--   The Theta Sum construction uses the norm mixed sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaSeriesSummable.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaSeriesSummable.lean#L15-L22

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_d7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SummableGaussianCoset
import Definitions.hex_e6.hex_ea.Def_ReciprocityTheory_ThetaSummability_TailSumEstimates_LatSumPi
import Definitions.hex_32.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaSeriesSummable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.ThetaSum
open scoped Classical

theorem GlobalTheory.CompanionTheory.SW.ThetaSum.norm_mixed_sq_le (F : Type) [Field F] [NumberField F] (y : F) :
    ‖mixedEmbedding F y‖ ^ 2 ≤ ∑ w : InfinitePlace F, (w y) ^ 2 := by sorry
