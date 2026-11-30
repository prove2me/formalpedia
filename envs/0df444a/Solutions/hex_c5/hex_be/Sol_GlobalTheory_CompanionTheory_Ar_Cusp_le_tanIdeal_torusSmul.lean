-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.le_tanIdeal_torusSmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:02:11.377131+00:00
-- url     : https://prove2.me/submissions/2670e9ba-4ec9-4200-976b-40c7af8368b2

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_91.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsAnalyticLogResolution
import Definitions.hex_2c.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_InverseDerivativeContinuity
import Definitions.hex_b6.hex_00.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConeTangentLiftInChart
import Theorems.hex_28.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_sum_pderiv_torus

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
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution {I : Ideal (MvPolynomial (Σ k, J k) ℂ)}
    (hI : ReciprocityTheory.AnForm.R.IsMultiHomogIdeal I) {z : (Σ k, J k) → ℂ} (hz : ∀ f ∈ I, eval z f = 0)
    (c : K → ℂ) : I ≤ tanIdeal z (torusSmul c z) := by
  obtain ⟨S, hS, rfl⟩ := hI
  rw [Ideal.span_le]
  intro s hs
  obtain ⟨a, ha⟩ := hS s hs
  have h0 := hz s (Ideal.subset_span hs)
  exact ⟨h0, sum_pderiv_torus ha c z h0⟩
end GlobalTheory.CompanionTheory.Ar.Cusp
