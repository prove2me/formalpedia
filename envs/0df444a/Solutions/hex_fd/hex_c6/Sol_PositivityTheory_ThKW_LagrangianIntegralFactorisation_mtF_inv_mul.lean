-- Prove2me | solution 1 for PositivityTheory.ThKW.LagrangianIntegralFactorisation.mtF_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:12:09.466759+00:00
-- url     : https://prove2.me/submissions/0ea306ec-15c4-4d52-82eb-3714e41a4d7c

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_4e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_73.hex_ff.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_Periodic
import Definitions.hex_b8.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_InvHerm
import Definitions.hex_94.hex_52.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LeviGLInvVal
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_OneAddPow
import Definitions.hex_24.hex_ee.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_MfacInvMul
import Definitions.hex_c5.hex_74.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_DiagonalLagrangianIntegralSiegelParabolicTransfo
import Theorems.hex_a8.hex_cb.Thm_PositivityTheory_ThKW_LagrangianIntegralFactorisation_mtF_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold
import Theorems.hex_37.hex_d5.Thm_GlobalTheory_WeilPartsF_mtF_mul
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.LagrangianIntegralFactorisation
open PositivityTheory.ThKW.ModulusFactorDefinition
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.ThKW.LagrangianIntegralFactorisation
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (a : GAF σ J) :
    mtF σ J a⁻¹ * mtF σ J a = 1 := by
  rw [← mtF_mul, inv_mul_cancel]
  unfold mtF
  rw [map_one, Units.val_one]
end PositivityTheory.ThKW.LagrangianIntegralFactorisation
