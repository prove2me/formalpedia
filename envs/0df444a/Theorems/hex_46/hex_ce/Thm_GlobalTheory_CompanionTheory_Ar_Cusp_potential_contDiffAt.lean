-- Prove2me | Theorems.hex_46.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_potential_contDiffAt
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.potential_contDiffAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:16:15.53488+00:00
-- url     : https://prove2.me/theorems/46ce5904-6a57-53da-8582-619a4202d37b
-- title:
--   Cusp: potential cont Diff At
-- statement:
--   The Cusp construction uses the potential cont Diff At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsPositivePotentialDominating.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsPositivePotentialDominating.lean#L20-L25

import Mathlib
import Definitions.hex_45.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PositionPot
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_5c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionOfPotentialOnModelStatement
import Definitions.hex_a2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotentialStatement
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_4d.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPositivePotentialDominating
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_90.hex_8e.Thm_ReciprocityTheory_AnForm_M_potential_contDiffAt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.potential_contDiffAt (A : FinHolAtlas e X) (P : LocPot X) (hP : IsPotential A P) (x : X)
    (j : Fin A.n) {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' P.U x) :
    ContDiffAt ℝ 2 (P.φ x ∘ (A.chart j).symm) y := by sorry
