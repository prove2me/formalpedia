-- Prove2me | solution 1 for GlobalTheory.StdRealLift.exists_real_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:24:06.097908+00:00
-- url     : https://prove2.me/submissions/fb198234-a5d1-4509-9c86-6f9b3a25e1d9

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_07.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorTestThetaZeroEqThetaSeries
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_c5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormRationality
import Definitions.hex_a2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealSmulSplit
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_e4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealPointStandardSourceUnitaryComponents
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_d1.hex_5b.Thm_GlobalTheory_RealLift_exists_real_lift
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.StdRealLift
namespace GlobalTheory.StdRealLift
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (C : Ctx S T) (v : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ), (∀ τ, (v τ)ᴴ * v τ = 1) → ∃ h ∈ GinfC S, ∀ τ, compAt C.θ τ (mt S h) = v τ := by
  intro D S T C v hv
  obtain ⟨L, hL, -⟩ := GlobalTheory.RealLift.exists_real_lift D C.θ S C.inf
  have hu : v ∈ HolDict.UG (gramAt D S) := by
    intro τ
    have hg : gramAt D S τ = 1 := by
      unfold gramAt
      rw [C.m.gS]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    show (v τ)ᴴ * gramAt D S τ * v τ = gramAt D S τ
    rw [hg, Matrix.mul_one]
    exact hv τ
  refine ⟨L v, (hL v hu).1, fun τ => ?_⟩
  rw [← (hL v hu).2 τ]
  clear hL hu hv
  unfold compAt archM
  ext i j
  rfl
end GlobalTheory.StdRealLift
