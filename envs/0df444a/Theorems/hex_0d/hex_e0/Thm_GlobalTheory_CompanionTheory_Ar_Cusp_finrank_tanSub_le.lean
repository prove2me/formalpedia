-- Prove2me | Theorems.hex_0d.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_finrank_tanSub_le
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.finrank_tanSub_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:49:45.016469+00:00
-- url     : https://prove2.me/theorems/0de02cbe-3308-5cd4-98be-54543921a13a
-- title:
--   Cusp: finrank tan Sub le
-- statement:
--   The Cusp construction uses the finrank tan Sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConeTangentLiftInChart.lean#L128-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConeTangentLiftInChart.lean#L128-L249

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_91.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsAnalyticLogResolution
import Definitions.hex_2c.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_InverseDerivativeContinuity
import Definitions.hex_b6.hex_00.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConeTangentLiftInChart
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
open MvPolynomial
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.finrank_tanSub_le {I : Ideal (MvPolynomial (Σ k, J k) ℂ)}
    (hI : ReciprocityTheory.AnForm.R.IsMultiHomogIdeal I) (p : (k : K) → J k) {z : (Σ k, J k) → ℂ}
    (hz : ∀ k, z ⟨k, p k⟩ ≠ 0) (hzI : ∀ f ∈ I, eval z f = 0) (e : ℕ)
    (hcard : Fintype.card (Σ k, J k) ≤
      Module.finrank ℂ (ReciprocityTheory.AnForm.R.jacSpanAt (ReciprocityTheory.AnForm.R.chartIdeal I p)
        (ReciprocityTheory.AnForm.R.affCoord p z)) + e) :
    Module.finrank ℂ (tanSub I z) ≤ e + Fintype.card K := by sorry
