-- Prove2me | Theorems.hex_2b.hex_a2.Thm_GlobalTheory_CompanionTheory_SW_ThetaSum_isUnit_det_of_orth
-- name    : GlobalTheory.CompanionTheory.SW.ThetaSum.isUnit_det_of_orth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:03:28.17159+00:00
-- url     : https://prove2.me/theorems/2ba2d074-59f5-59a4-b442-2fe34e2cac77
-- title:
--   Theta Sum: is Unit det of orth
-- statement:
--   The Theta Sum construction uses the is Unit det of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaSeriesSummable.lean#L90-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaSeriesSummable.lean#L90-L99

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

theorem GlobalTheory.CompanionTheory.SW.ThetaSum.isUnit_det_of_orth {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (G C : Matrix ι ι R)
    (h : Gᵀ * C * G = C) (hC : IsUnit C.det) : IsUnit G.det := by sorry
