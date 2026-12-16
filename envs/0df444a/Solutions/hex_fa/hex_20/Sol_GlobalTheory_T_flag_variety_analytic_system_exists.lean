-- Prove2me | solution 1 for GlobalTheory.T.flag_variety_analytic_system_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:22:37.564141+00:00
-- url     : https://prove2.me/submissions/869a5148-de7b-40c9-8ccc-ce600ecc2cce

import Mathlib
import Definitions.hex_5e.hex_66.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyAnalyticSystemExists
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_2d.hex_02.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyAnalyticSystemExistsStatement
import Theorems.hex_3f.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_PB_flagVarieties_flagSys
import Theorems.hex_09.hex_12.Thm_P2M_GroundTheory_Heights__Heights_PlaneSliceMass_line_ae198cc5be7f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Inputs → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] [Nonempty Ψ] (N : ℕ), 2 ≤ N → ∃ (d : ℕ) (S : AnSys (d + 1) (Ψ × Fin N)) (Re : Realis S (PFl Ψ N)), d + 1 = antisymDegree Ψ N ∧ Re.deg = 1 ∧ (∀ p, Re.ref p = yLineFl Ψ N p) ∧ (∀ p t, Re.line p t = yLineFl Ψ N p) ∧ Nonempty (FlagSys Re N) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.flagVarieties_flagSys | exact GlobalTheory.CompanionTheory.Ar.PB.flagVarieties_flagSys | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.flagVarieties_flagSys <;> assumption)
end _root_.GlobalTheory.T
