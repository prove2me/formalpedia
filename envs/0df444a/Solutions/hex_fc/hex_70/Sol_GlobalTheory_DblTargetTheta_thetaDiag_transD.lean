-- Prove2me | solution 1 for GlobalTheory.DblTargetTheta.thetaDiag_transD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T20:40:45.560157+00:00
-- url     : https://prove2.me/submissions/1e42cfac-e2f8-406c-893c-59f3b977f872

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDblCoordDblD
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilSectionDegeneratePrincipalSeriesLaw
import Definitions.hex_83.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedModelFormulasWittTarget
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_7b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaFunctionThetaTransformRationalDarboux
import Definitions.hex_a0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagonalSiegelParabolicRule
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.DblTargetTheta
open MeasureTheory Formalism.IndefR.Datum GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw
variable {D : D7}
namespace GlobalTheory.DblTargetTheta
theorem _root_.solution (S T : HSp D) (JB : Matrix (Fin S.rank) (Fin S.rank) D.host.E) (ξ : AE D) (κ : Type) [Fintype κ]
    (co : GlobalTheory.WeilM.Darboux (GlobalTheory.WeilM.symp (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA D.sp.cm.sig) ξ
      (incM D.host.F ((dblSp T).gramᵀ)) (incM D.host.F JB)) κ)
    (ψ : AddChar (AF D.host.F) ℂ) (ν : Measure (WO T S)) (𝓕 : Set (WO T S)) (Ψ : (κ → AF D.host.F) → ℂ) :
    GlobalTheory.DiagSiegel.thetaDiagInt ν 𝓕 (GlobalTheory.WeilSchrodinger.thetaTr D.host.F
                 (GlobalTheory.WeilSchrodinger.transD (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA D.sp.cm.sig) co) ψ Ψ) =
      ∫ w in 𝓕, GlobalTheory.WeilSchrodinger.thetaTr D.host.F co ψ Ψ (GlobalTheory.DiagSiegel.diagMat w)ᵀ ∂ν := by
  unfold GlobalTheory.DiagSiegel.thetaDiagInt
  congr 1
end GlobalTheory.DblTargetTheta
