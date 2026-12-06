-- Prove2me | Theorems.hex_28.hex_cd.Thm_GlobalTheory_SmoothAverage_SmoothFamily_hasDerivAt
-- name    : GlobalTheory.SmoothAverage.SmoothFamily.hasDerivAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:20:46.577281+00:00
-- url     : https://prove2.me/theorems/28cd894d-f135-5d34-8881-3e728a03514e
-- title:
--   Smooth Family: has Deriv At
-- statement:
--   The Smooth Family construction uses the has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableOfContinuous.lean#L177-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableOfContinuous.lean#L177-L191

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_50.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorWordActionContinuous
import Definitions.hex_e8.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivedActionSmoothVectorRealLinear
import Definitions.hex_d3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevContinuousFormSumLieWordInner
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDeriv
import Definitions.hex_34.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfContinuous
import Theorems.hex_81.hex_b2.Thm_GlobalTheory_UnitarySmVec_pr_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.L2.Theta Formalism.QuantumDeterminants Matrix GlobalTheory.SmVec GlobalTheory.SmVec.WordCont MeasureTheory Filter Asymptotics
open GlobalTheory.UnitarySmVec (pr pr_zero pr_succ pr_conj)
open scoped ContDiff InnerProductSpace Topology
open GlobalTheory GlobalTheory.SmoothAverage
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Matrix (Fin n) (Fin n) ℂ} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable [CompleteSpace H] {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  (μ : Measure K) [IsFiniteMeasureOnCompacts μ]

theorem GlobalTheory.SmoothAverage.SmoothFamily.hasDerivAt (hG : IsUnit G) (hπ : IsURepOn (UH G) π) {F : K → H} (hF : SmoothFamily G π F)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieG G) :
    HasDerivAt (fun t : ℝ => π (NormedSpace.exp (t • X)) (∫ k, F k ∂μ)) (∫ k, dRep π X (F k) ∂μ) 0 := by sorry
