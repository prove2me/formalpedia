-- Prove2me | solution 1 for RootFieldNumerics.Ref.Flat.isOpen_NZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:59:18.768824+00:00
-- url     : https://prove2.me/submissions/1c8c40e8-5947-4495-a2d9-f4a5392dc543

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_57.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPoint
import Definitions.hex_a4.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionPotentialPullback
import Definitions.hex_a2.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionReindexed
import Definitions.hex_47.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsHermLineOfLocalSmooth
import Definitions.hex_be.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FubiniStudyMetricSmooth
import Definitions.hex_d7.hex_fa.Def_Development_WeilBound_CoreStatements_FlagImmersions_ValNeOfIntegral
import Theorems.hex_e1.hex_cc.Thm_RootFieldNumerics_Ref_Flat_analytic_aeval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open ReciprocityTheory.AnForm.M
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
open RootFieldNumerics.Ref.Flat
open GlobalTheory.CompanionTheory.Ar.LocVal
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace RootFieldNumerics.Ref.Flat
theorem _root_.solution {ks : K} (d : ι ks × MRing ι × MRing ι) : IsOpen {z | NZ d z} := by
  have c1 : Continuous fun z : (Σ k, ι k) → ℂ => aeval z d.2.1 :=
    continuous_iff_continuousAt.2 fun z => (analytic_aeval _ z).continuousAt
  have c2 : Continuous fun z : (Σ k, ι k) → ℂ => aeval z d.2.2 :=
    continuous_iff_continuousAt.2 fun z => (analytic_aeval _ z).continuousAt
  exact (isOpen_ne_fun (continuous_apply _) continuous_const).inter
    ((isOpen_ne_fun c1 continuous_const).inter (isOpen_ne_fun c2 continuous_const))
end RootFieldNumerics.Ref.Flat
