-- Prove2me | Theorems.hex_25.hex_8d.Thm_RootFieldNumerics_Ref_exists_line
-- name    : RootFieldNumerics.Ref.exists_line
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:26:16.659185+00:00
-- url     : https://prove2.me/theorems/258da07f-3485-5e68-bcad-b969edfd154d
-- title:
--   Ref: exists line
-- statement:
--   The Ref construction uses the exists line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ValNeOfIntegral.lean#L214-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ValNeOfIntegral.lean#L214-L369

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_57.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPoint
import Definitions.hex_a4.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionPotentialPullback
import Definitions.hex_a2.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionReindexed
import Definitions.hex_47.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsHermLineOfLocalSmooth
import Definitions.hex_be.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FubiniStudyMetricSmooth
import Definitions.hex_d7.hex_fa.Def_Development_WeilBound_CoreStatements_FlagImmersions_ValNeOfIntegral
import Theorems.hex_bc.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_Lat_exists_line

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

theorem RootFieldNumerics.Ref.exists_line {K₀ K : Type} [Fintype K₀] [Fintype K] [DecidableEq K] {ι₀ : K₀ → Type}
    {ι : K → Type} [∀ k, Fintype (ι₀ k)] [∀ k, Fintype (ι k)] {Ω₀ Ω : Type} [Field Ω₀] [Field Ω]
    (y₀ : (Σ k, ι₀ k) → Ω₀) (y : (Σ k, ι k) → Ω) (i : Ω₀ →+* Ω) {κ : K₀ → K} {v : (Σ k, ι₀ k) → Σ k, ι k}
    (hv : IsBlockMap κ v) (hy : ∀ p, y (v p) = i (y₀ p)) {D : ℕ} (hA : IsArithVar (mCoordIdeal y) (D + 1))
    (A : HermLine ι₀) (hAs : IsSmoothHerm A) {m l : ℕ} (s : Fin l → Ω₀)
    (hs : ∀ j, s j ∈ chartLatNm y₀ (fun k => m * A.a k - 1) 1)
    (hs' : ∀ z ∈ Small.ptsOver ℂ (mCoordIdeal y₀),
      ∃ (j : Fin l) (val : ℂ), val ≠ 0 ∧ Small.HasVal y₀ (fun k => m * A.a k - 1) (s j) z val)
    (ks : K) (hks : ks ∉ Set.range κ) (e : Fin l ≃ ι ks) (he : ∀ j, y ⟨ks, e j⟩ = i (s j)) (n : ℕ) :
    ∃ H : HermLine ι, IsSmoothHerm H ∧ H.a = (n : ℤ) • (pullDeg κ 1 + Pi.single ks 1) ∧
      ∀ (J : Ideal (MRing ι)) (R : AnLogRes (mCoordIdeal y) J D),
        PB.SamePot R.A Set.univ (potOf R H) ((potOf R (pullHerm hv A)).rsmul ((n : ℝ) * m)) := by sorry
