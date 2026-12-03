-- Prove2me | Theorems.hex_0a.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_chart_levi_split
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.chart_levi_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T02:46:59.577532+00:00
-- url     : https://prove2.me/theorems/0ac3f7b1-3ebe-5350-a9ae-b71a124d2021
-- title:
--   Cusp: chart levi split
-- statement:
--   The Cusp construction uses the chart levi split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HeightBoundFullIntersectionSystem.lean#L110-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HeightBoundFullIntersectionSystem.lean#L110-L127

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_97.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SemipositiveLeviOfLogMetricStatement
import Definitions.hex_59.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformLeviPositivityOnChartsStatement
import Definitions.hex_8f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalFactorSmoothHermitianMetricStatement
import Definitions.hex_b7.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightDominatesEventuallyStatement
import Definitions.hex_d4.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedLeviLowerBoundEventuallyStatement
import Definitions.hex_7b.hex_10.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AmpleOnGenericFibreOfSemipositiveStatement
import Definitions.hex_66.hex_db.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NefOnFibresAddNonnegStatement
import Definitions.hex_7c.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HeightBoundFullIntersectionSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open MuPos
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.chart_levi_split (D : ComponentData II Ψ K J Ω W) (S : Finset ℕ) (hS : S ⊆ D.S)
    (A : HermLine J) (hA : IsSmoothHerm A) (F : (Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ) → ℝ) (a : Fin D.nCharts) (p q : ℕ) (hq : q ≠ 0)
    (t : Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ) (ht : ‖t‖ ≤ 1 / 2)
    (hform : ∀ s ∈ Metric.ball (0 : Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ) 1, Real.log (A.h ((D.chart a).γ s)) =
      q * (F s + ∑ r ∈ S, Real.log (D.vertFactor r ((D.chart a).γ s))) + p * Real.log (D.A'.h ((D.chart a).γ s)))
    (v : Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ) :
    levi (fun s => Real.log (A.h ((D.chart a).γ s))) t v =
      q * levi F t v + p * levi (fun s => Real.log (D.A'.h ((D.chart a).γ s))) t v := by sorry
