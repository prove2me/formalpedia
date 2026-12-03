-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.RefTower.line_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T23:19:50.566225+00:00
-- url     : https://prove2.me/submissions/ad328b7e-e7bc-44d7-9951-6c9950f80e3c

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_e4.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootHeightDifferenceBoundStatement
import Definitions.hex_01.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightInvariantScalingStatement
import Definitions.hex_12.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightOfZeroDimVarietyStatement
import Definitions.hex_1f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProjectStatement
import Definitions.hex_8f.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominantWeightGapShiftStatement
import Definitions.hex_93.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI5OfReference

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.RefTower
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Ht.RefTower
theorem _root_.solution (M : RootModel Ψ N) (t : ℝ) (j : Option (Ψ × Fin N)) : IsSmoothHerm (M.line t j) := by
  cases j with
  | none => exact M.A_smooth
  | some r => exact M.x_smooth t r
end GlobalTheory.CompanionTheory.Ar.Ht.RefTower
