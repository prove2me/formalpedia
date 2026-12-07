-- Prove2me | solution 1 for GlobalTheory.ThK.WeilCont.weak_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:53:24.130227+00:00
-- url     : https://prove2.me/submissions/e6cd4a16-ca72-469f-9a74-5b33acf7dfd5

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_78.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartzStatement
import Definitions.hex_26.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryLocallyCompactHausdorff
import Definitions.hex_3c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeaklyConvergentSchwartzBoundedStatement
import Definitions.hex_da.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakBoundedSchwartzTendstoStatement
import Definitions.hex_0f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorContinuous
import Theorems.hex_5e.hex_90.Thm_GlobalTheory_ThK_WeilCont_exists_adm
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_d2.hex_ba.Thm_GlobalTheory_ThK_acts_locOpInf
import Theorems.hex_ae.hex_ff.Thm_GlobalTheory_ThK_exists_rest_inf
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.WeilCont
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.WeilCont
theorem _root_.solution (B : Base F E) {a a' : ℕ} (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (hT : IsTriple B G X om om')
    (hacts : ∀ g ∈ UAt σ G.V' (evI F), ∀ f : SInf F (Fin a' × Fin (a + a')), ∃ f₁ : SInf F (Fin a' × Fin (a + a')),
      Acts (evI F) (om' (g, 1)) f f₁)
    (f : SInf F (Fin a' × Fin (a + a'))) (T : SInf F (Fin a' × Fin (a + a')) →L[ℂ] ℂ) :
    ContinuousOn (fun g => T (locOpInf (om' (g, 1)) f)) (UAt σ G.V' (evI F)) := by
  obtain ⟨r, h0, hr⟩ := exists_rest_inf F (Fin a' × Fin (a + a'))
  obtain ⟨l, hl, hlT⟩ := exists_adm T
  have hc : Continuous fun g : UA σ G.V'.J => l (om' (g, 1) (tens (evI F) (⇑f) r)) :=
    (hT.weil'.2.2 l hl _ (hr f).2).comp (continuous_id.prodMk continuous_const)
  refine (hc.continuousOn.const_smul (r 0)⁻¹).congr fun g hg => ?_
  change T (locOpInf (om' (g, 1)) f) = (r 0)⁻¹ • l (om' (g, 1) (tens (evI F) (⇑f) r))
  rw [acts_locOpInf (hacts g hg f) r (hr f), hlT (locOpInf (om' (g, 1)) f) r (hr f).1, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
end GlobalTheory.ThK.WeilCont
