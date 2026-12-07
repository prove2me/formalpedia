-- Prove2me | solution 1 for GlobalTheory.SplitLiftCoord.torus_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:22:04.459566+00:00
-- url     : https://prove2.me/submissions/2e880af8-32a0-4aa3-b7d8-d607e32fe8b7

import Mathlib
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_9d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfCartan
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaDescentIdentity
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_e6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneGramRestriction
import Theorems.hex_59.hex_37.Thm_GlobalTheory_SplitLiftCoord_levi_blocks
import Theorems.hex_9a.hex_17.Thm_GlobalTheory_SplitLiftCoord_scalar_fin_one_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a5.hex_35.Thm_GlobalTheory_IndLineGL_torusPt_one
import Theorems.hex_d4.hex_6e.Thm_GlobalTheory_IndLineGL_torusPt_two
import Theorems.hex_5a.hex_77.Thm_GlobalTheory_IndLineGL_torusPt_zero
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
noncomputable section
open GlobalTheory GlobalTheory.SplitLiftCoord
open Matrix
open GlobalTheory.SmGL GlobalTheory.IndLineGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.SplitLiftCoord
theorem _root_.solution {n m : ℕ} (e : (Σ i : Fin 3, Fin (blk3 m i)) ≃ Fin n) (t₁ t₂ : kˣ) :
    (leviEmb k e (torusPt k m t₁ t₂)).val.submatrix ((threeBlockSumEquiv m).trans e) ((threeBlockSumEquiv m).trans e) =
      fromBlocks (of fun _ _ => (t₁ : k)) 0 0 (fromBlocks (1 : GL (Fin m) k).val 0 0 (of fun _ _ => (t₂ : k))) := by
  refine levi_blocks e _ t₁ t₂ 1 (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
  · obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    rw [torusPt_zero]
    exact scalar_fin_one_apply t₁ i
  · rw [torusPt_one]
    rfl
  · obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    rw [torusPt_two]
    exact scalar_fin_one_apply t₂ i
end GlobalTheory.SplitLiftCoord
