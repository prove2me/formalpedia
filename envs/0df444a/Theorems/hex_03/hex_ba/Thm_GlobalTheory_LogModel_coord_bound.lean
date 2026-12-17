-- Prove2me | Theorems.hex_03.hex_ba.Thm_GlobalTheory_LogModel_coord_bound
-- name    : GlobalTheory.LogModel.coord_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:19:35.895154+00:00
-- url     : https://prove2.me/theorems/03ba6590-fcb6-5d04-8363-47d283d34b0a
-- title:
--   Log Model: coord bound
-- statement:
--   The Log Model construction uses the coord bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogBallBoundLocalChart.lean#L65-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogBallBoundLocalChart.lean#L65-L99

import Mathlib
import Definitions.hex_45.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBallBd
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_f4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalInverseQuantitativeBallStatement
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNegLogBallBoundStatement
import Definitions.hex_a9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBallBoundLocalChart
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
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
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.LogModel
open Metric

theorem GlobalTheory.LogModel.coord_bound {d : ℕ} (Ψ : ReciprocityTheory.L2DbarEstimates.V d → ReciprocityTheory.L2DbarEstimates.V d) (S : Set (ReciprocityTheory.L2DbarEstimates.V d)) (J L : ℝ)
    (hJ : 0 < J) (hL : 0 ≤ L) (hinj : Set.InjOn Ψ S) (hd : ∀ v ∈ S, HasFDerivAt Ψ (fderiv ℝ Ψ v) v)
    (hdet : ∀ v ∈ S, J ≤ |(fderiv ℝ Ψ v).det|) (hn : ∀ v ∈ S, ‖fderiv ℝ Ψ v‖ ≤ L) (hc : ContinuousOn Ψ S)
    (i : Fin d) (v : ReciprocityTheory.L2DbarEstimates.V d) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : (L + 1) * ρ ≤ 1) (hsub : ball v ρ ⊆ S) :
    IntegrableOn (fun x => max 0 (-Real.log (‖Ψ x i‖ ^ 2))) (ball v ρ) ∧
      ∫ x in ball v ρ, max 0 (-Real.log (‖Ψ x i‖ ^ 2)) ≤
        J⁻¹ * ((Real.pi * ((L + 1) * ρ) ^ 2) ^ d * (1 - 2 * Real.log (((L + 1) * ρ) ^ 2))) := by sorry
