-- Prove2me | Theorems.hex_0b.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_HS_SphereMean_pi_ballP
-- name    : GlobalTheory.CompanionTheory.Ar.HS.SphereMean.pi_ballP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:40:43.418084+00:00
-- url     : https://prove2.me/theorems/0b5e076b-aa00-5c21-895b-eede88c3d3ca
-- title:
--   Sphere Mean: pi ball P
-- statement:
--   The Sphere Mean construction uses the pi ball P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SphereMeanEqMahler.lean#L86-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SphereMeanEqMahler.lean#L86-L96

import Mathlib
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
import Definitions.hex_fb.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanEqMahler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.HS NumberField MeasureTheory Matrix GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HS GlobalTheory.CompanionTheory.Ar.HS.SphereMean
open Metric Set
open scoped ENNReal Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem GlobalTheory.CompanionTheory.Ar.HS.SphereMean.pi_ballP (μ : Measure E) [μ.IsAddHaarMeasure] (k : ℕ) :
    Measure.pi (fun _ : Fin k => ballP μ) =
      ((Measure.pi fun _ : Fin k => μ) (Set.pi univ fun _ => ball (0 : E) 1))⁻¹ •
        (Measure.pi fun _ : Fin k => μ).restrict (Set.pi univ fun _ => ball (0 : E) 1) := by sorry
