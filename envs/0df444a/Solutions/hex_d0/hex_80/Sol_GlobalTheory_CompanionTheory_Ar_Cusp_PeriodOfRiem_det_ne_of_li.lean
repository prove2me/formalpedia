-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.PeriodOfRiem.det_ne_of_li
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T17:29:15.180284+00:00
-- url     : https://prove2.me/submissions/0a1e2693-fc7c-41ae-9e49-f018b648a88a

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_0e.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicPeriodFamily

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PeriodOfRiem
variable {g : ℕ} {Λ : Type} [AddCommGroup Λ]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.PeriodOfRiem
theorem _root_.solution {v : Fin g → Fin g → ℂ} (h : LinearIndependent ℂ v) :
    (Matrix.of fun a j => v j a).det ≠ 0 := by
  have h1 : IsUnit (Matrix.of v) := Matrix.linearIndependent_rows_iff_isUnit.1 h
  have h2 : (Matrix.of fun a j => v j a) = (Matrix.of v)ᵀ := rfl
  rw [h2, det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 h1).ne_zero
end GlobalTheory.CompanionTheory.Ar.Cusp.PeriodOfRiem
