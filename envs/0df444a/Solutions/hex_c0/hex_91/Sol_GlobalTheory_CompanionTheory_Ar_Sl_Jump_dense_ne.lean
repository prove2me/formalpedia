-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.Jump.dense_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:59:25.22427+00:00
-- url     : https://prove2.me/submissions/3f2004fa-e400-429f-b9e9-cf4f25833ca0

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_38.hex_11.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LevelThreeSeparatesTangents
import Definitions.hex_c9.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaDerivativeBound
import Theorems.hex_68.hex_b8.Thm_GlobalTheory_SCV_analyticAt_of_differentiableOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Jump
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open Filter Topology
namespace GlobalTheory.CompanionTheory.Ar.Sl.Jump
theorem _root_.solution {g : ℕ} {θ : (Fin g → ℂ) → ℂ} (hd : Differentiable ℂ θ) (h0 : θ ≠ 0) :
    IsOpen {x | θ x ≠ 0} ∧ Dense {x | θ x ≠ 0} := by
  have han : AnalyticOnNhd ℂ θ Set.univ := fun x _ =>
    SCV.analyticAt_of_differentiableOn (s := Set.univ) hd.differentiableOn univ_mem
  refine ⟨isOpen_ne_fun hd.continuous continuous_const, fun x => ?_⟩
  by_contra hx
  apply h0
  refine han.eq_of_eventuallyEq (g := 0) (z₀ := x) analyticOnNhd_const ?_
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
  by_contra hy'
  exact hy (subset_closure hy')
end GlobalTheory.CompanionTheory.Ar.Sl.Jump
