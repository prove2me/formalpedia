-- Prove2me | Theorems.hex_30.hex_2c.Thm_GlobalTheory_T_log_ball_bound_local_chart
-- name    : GlobalTheory.T.log_ball_bound_local_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:20:56.004839+00:00
-- url     : https://prove2.me/theorems/302c419b-6b54-51db-876f-07416e633e99
-- title:
--   T: log ball bound local chart
-- statement:
--   The T construction uses the log ball bound local chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogBallBoundLocalChartStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogBallBoundLocalChartStatement.lean#L15-L16

import Mathlib
import Definitions.hex_a9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBallBoundLocalChart
import Definitions.hex_45.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBallBd
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_73.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBallBoundLocalChartStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open AlgebraicGeometry MeasureTheory GlobalTheory.ChernReg GlobalTheory.ShFam GlobalTheory.CxPts Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_ball_bound_local_chart : ∀ {d : ℕ} (U : Set (ReciprocityTheory.L2DbarEstimates.V d)) (v₀ : ReciprocityTheory.L2DbarEstimates.V d) (Φ : ReciprocityTheory.L2DbarEstimates.V d → (Fin d → ℂ)) (H f : ReciprocityTheory.L2DbarEstimates.V d → ℝ) (I : Finset (Fin d)), IsOpen U → v₀ ∈ U → ContDiffOn ℝ 1 Φ U → Function.Bijective (fderiv ℝ Φ v₀) → ContinuousOn H U → (∀ v, 0 ≤ f v) → (∀ v ∈ U, (∀ i ∈ I, Φ v i ≠ 0) → f v = H v - ∑ i ∈ I, Real.log (‖Φ v i‖ ^ 2)) → GlobalTheory.LogMean.LogBallBd f v₀ (2 * d) := by sorry
