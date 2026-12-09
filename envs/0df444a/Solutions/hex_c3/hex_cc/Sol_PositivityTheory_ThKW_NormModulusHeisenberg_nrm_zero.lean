-- Prove2me | solution 1 for PositivityTheory.ThKW.NormModulusHeisenberg.nrm_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T18:41:12.728791+00:00
-- url     : https://prove2.me/submissions/8dcbf70b-04c1-490d-ad64-882136819a27

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_4e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
import Definitions.hex_db.hex_65.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_Mfac
import Definitions.hex_8b.hex_b2.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_DCdE
import Definitions.hex_85.hex_1a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_DiagonalLagrangianIntegralSiegelParabolicTransfoAlt
import Definitions.hex_e2.hex_23.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_UnitCoef
import Definitions.hex_aa.hex_d9.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_IntegralMul
import Definitions.hex_89.hex_be.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_PrSingle
import Definitions.hex_24.hex_ee.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_MfacInvMul
import Theorems.hex_0f.hex_6c.Thm_PositivityTheory_ThKW_NormModulusHeisenberg_heisOF_zero
import Theorems.hex_ae.hex_7a.Thm_GlobalTheory_SmoothAutCheck_mul_conj
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.NormModulusHeisenberg
open PositivityTheory.ThKW.ModulusFactorDefinition PositivityTheory.ThKW.ModulusDerivativeNormalisation
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.ThKW.NormModulusHeisenberg
theorem _root_.solution (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E)
    (ξ₀ : E) (ψ : AddChar (AF F) ℂ) (ν : Measure (WOF F E nS nT)) (𝓕 : Set (WOF F E nS nT))
    (f : WOF F E nS (nT + nT) → ℂ) :
    nrm σ JS JT ξ₀ ψ ν 𝓕 f 0 = ((‖GlobalTheory.LagrTheta.lagrInt ν 𝓕 (dC (AF F ⊗[F] E) nT) f‖ ^ 2 : ℝ) : ℂ) := by
  unfold nrm
  rw [Matrix.mul_zero, heisOF_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq]
end PositivityTheory.ThKW.NormModulusHeisenberg
