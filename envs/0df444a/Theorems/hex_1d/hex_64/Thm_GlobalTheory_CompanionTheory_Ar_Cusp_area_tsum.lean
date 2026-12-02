-- Prove2me | Theorems.hex_1d.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_area_tsum
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.area_tsum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:10:19.809802+00:00
-- url     : https://prove2.me/theorems/1d64b651-b39b-5539-a9ec-aec20836e223
-- title:
--   Cusp: area tsum
-- statement:
--   The Cusp construction uses the area tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SheetCoverOfArithmeticVariety.lean#L397-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SheetCoverOfArithmeticVariety.lean#L397-L411

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4f.hex_2b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeG
import Definitions.hex_0e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeL
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_58.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticOnNhdOfDifferentiableOn
import Definitions.hex_03.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityChangeOfVariables
import Definitions.hex_50.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SheetCoverOfArithmeticVariety
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.area_tsum {n : ℕ} (O : ℕ → Set (Fin n → ℂ)) (Q : ℕ → (Fin n → ℂ) → Fin n → ℂ)
    (h : ℕ → (Fin n → ℂ) → ℝ) (hO : ∀ m, IsOpen (O m))
    (hQ : ∀ m, ∀ u ∈ O m, AnalyticAt ℂ (Q m) u ∧
      LinearMap.det (fderiv ℂ (Q m) u : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) ≠ 0)
    (hh : ∀ m, IntegrableOn (h m) (O m)) (hfin : ∀ m y, (O m ∩ Q m ⁻¹' {y}).Finite)
    (hs : Summable fun m => ∫ u in O m, |h m u|) :
    ∫ y, ∑' m, fibSum (O m) (Q m) (h m) y = ∑' m, ∫ u in O m, h m u := by sorry
