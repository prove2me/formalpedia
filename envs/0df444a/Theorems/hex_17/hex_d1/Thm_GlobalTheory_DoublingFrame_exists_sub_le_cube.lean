-- Prove2me | Theorems.hex_17.hex_d1.Thm_GlobalTheory_DoublingFrame_exists_sub_le_cube
-- name    : GlobalTheory.DoublingFrame.exists_sub_le_cube
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:46:51.74063+00:00
-- url     : https://prove2.me/theorems/17d14ee7-caf5-5907-b6f7-73c48305dc21
-- title:
--   Doubling Frame: exists sub le cube
-- statement:
--   The Doubling Frame construction uses the exists sub le cube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualRiemannFramedCharts.lean#L28-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualRiemannFramedCharts.lean#L28-L74

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_c9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodChartDualRiemannStatement
import Definitions.hex_e4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLogOnConvex
import Definitions.hex_6c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormFderivLeOfClosedBallSubset
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_f1.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRiemannFramedCharts
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat IsMetric cov IsFactor IsPeriodMap transl per)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.DoublingFrame
open Metric Asymptotics
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [FiniteDimensional ℂ F]

theorem GlobalTheory.DoublingFrame.exists_sub_le_cube {O : Set (E × F)} {v₀ : E} {φ : E × F → ℂ} (hO : IsOpen O) (h0 : (v₀, (0 : F)) ∈ O)
    (hφ : DifferentiableOn ℂ φ O) : ∃ (r : ℝ) (q : E × F → ℂ), 0 < r ∧ ball v₀ r ×ˢ ball (0 : F) r ⊆ O ∧
      DifferentiableOn ℂ q (ball v₀ r ×ˢ univ) ∧
      ∀ P ∈ ball v₀ r ×ˢ ball (0 : F) r, ‖φ P - q P‖ ≤ (‖P.2‖ / r) ^ 3 := by sorry
