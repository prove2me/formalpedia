-- Prove2me | Theorems.hex_0b.hex_88.Thm_RootFieldNumerics_Ref_Flat_NZ_smul
-- name    : RootFieldNumerics.Ref.Flat.NZ_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:26:45.397039+00:00
-- url     : https://prove2.me/theorems/0b88efeb-2f01-5312-acc2-dff063a6c614
-- title:
--   Flat: NZ smul
-- statement:
--   The Flat construction uses the NZ smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ValNeOfIntegral.lean#L88-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ValNeOfIntegral.lean#L88-L122

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_57.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPoint
import Definitions.hex_a4.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionPotentialPullback
import Definitions.hex_a2.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionReindexed
import Definitions.hex_47.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsHermLineOfLocalSmooth
import Definitions.hex_be.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FubiniStudyMetricSmooth
import Definitions.hex_d7.hex_fa.Def_Development_WeilBound_CoreStatements_FlagImmersions_ValNeOfIntegral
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

theorem RootFieldNumerics.Ref.Flat.NZ_smul {y : (Σ k, ι k) → Ω} {a : K → ℤ} {ks : K} {d : ι ks × MRing ι × MRing ι}
    (h : Rep y a ks d) {z : (Σ k, ι k) → ℂ} (n : NZ d z) {c : K → ℂ} (hc : ∀ k, c k ≠ 0) :
    NZ d (fun p => c p.1 * z p) ∧ Real.log ‖rho d (fun p => c p.1 * z p)‖ =
      Real.log ‖rho d z‖ + ∑ k, (((Pi.single ks 1 - a : K → ℤ) k : ℤ) : ℝ) * Real.log ‖c k‖ := by sorry
