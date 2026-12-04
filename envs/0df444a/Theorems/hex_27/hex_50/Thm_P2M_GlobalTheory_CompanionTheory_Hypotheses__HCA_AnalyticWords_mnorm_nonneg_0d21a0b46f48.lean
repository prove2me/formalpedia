-- Prove2me | Theorems.hex_27.hex_50.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_mnorm_nonneg_0d21a0b46f48
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_mnorm_nonneg_0d21a0b46f48
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:54:05.865181+00:00
-- url     : https://prove2.me/theorems/2750d819-c693-50db-bb5f-1fbaaa1c9176
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words mnorm nonneg 0d21a0b46f48: P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words mnorm nonneg 0d21a0b46f48
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words mnorm nonneg 0d21a0b46f48 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words mnorm nonneg 0d21a0b46f48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticOnUJOfWordBound.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticOnUJOfWordBound.lean#L61-L62

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_b5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticVectorExponentialSeriesStatement
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothVectorsInvariantSubspaceStatement
import Definitions.hex_1f.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVectorStatement
import Definitions.hex_91.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditiveStatement
import Definitions.hex_81.hex_09.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CommutatorAdjointHolds
import Definitions.hex_54.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticOnUJOfWordBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff NNReal ENNReal
open Topology Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.AnalyticWords
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Jε" => ReciprocityTheory.ChartRestriction.DS.Jm

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_mnorm_nonneg_0d21a0b46f48 (X : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ mnorm X := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«AnalyticWords».«mnorm_nonneg» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_mnorm_nonneg_0d21a0b46f48
