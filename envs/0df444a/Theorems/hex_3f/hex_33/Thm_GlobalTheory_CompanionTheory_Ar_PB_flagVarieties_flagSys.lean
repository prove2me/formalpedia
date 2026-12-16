-- Prove2me | Theorems.hex_3f.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_PB_flagVarieties_flagSys
-- name    : GlobalTheory.CompanionTheory.Ar.PB.flagVarieties_flagSys
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T21:19:44.853213+00:00
-- url     : https://prove2.me/theorems/3f331d65-8896-5de7-bc62-2485d125c4a1
-- title:
--   PB: flag Varieties flag Sys
-- statement:
--   The PB construction uses the flag Varieties flag Sys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagVarietyAnalyticSystemExists.lean#L18-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagVarietyAnalyticSystemExists.lean#L18-L49

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_ec.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverDegreeOneRealisationStatement
import Definitions.hex_14.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticDataFubiniStudyStatement
import Definitions.hex_0d.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyArithmeticStatement
import Definitions.hex_45.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyModelBaseMetricStatement
import Definitions.hex_49.hex_17.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverRealisationPullbackStatement
import Definitions.hex_93.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticDataUniformisedStatement
import Definitions.hex_5e.hex_66.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyAnalyticSystemExists
import Theorems.hex_09.hex_12.Thm_P2M_GroundTheory_Heights__Heights_PlaneSliceMass_line_ae198cc5be7f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB

theorem GlobalTheory.CompanionTheory.Ar.PB.flagVarieties_flagSys : Inputs → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] [Nonempty Ψ] (N : ℕ), 2 ≤ N →
    ∃ (d : ℕ) (S : AnSys (d + 1) (Ψ × Fin N)) (Re : Realis S (PFl Ψ N)), d + 1 = antisymDegree Ψ N ∧
      Re.deg = 1 ∧ (∀ p, Re.ref p = yLineFl Ψ N p) ∧ (∀ p t, Re.line p t = yLineFl Ψ N p) ∧
      Nonempty (FlagSys Re N) := by sorry
