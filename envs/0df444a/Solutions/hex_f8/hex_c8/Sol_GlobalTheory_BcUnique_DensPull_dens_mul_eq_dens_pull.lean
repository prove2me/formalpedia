-- Prove2me | solution 1 for GlobalTheory.BcUnique.DensPull.dens_mul_eq_dens_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:03:18.503029+00:00
-- url     : https://prove2.me/submissions/a59dfba8-e643-476e-962e-42484c7c9a9a

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_11.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensMulPullHeadL
import Definitions.hex_ff.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityStandardVolumeFormProduct
import Theorems.hex_70.hex_5c.Thm_GlobalTheory_BcUnique_DensPull_wl_mul_rho
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_17.hex_59.Thm_GlobalTheory_CxForm_dens_vol
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_42.hex_99.Thm_GlobalTheory_LocFub_TopDens_dens_gen
import Theorems.hex_c0.hex_f9.Thm_GlobalTheory_LocFub_TopDens_dens_smul
import Theorems.hex_5f.hex_08.Thm_GlobalTheory_LocFub_TopDens_pull_fibL_last
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real Topology
open GlobalTheory GlobalTheory.BcUnique GlobalTheory.BcUnique.DensPull
open GlobalTheory.LocFub GlobalTheory.LocFub.TopDens
namespace GlobalTheory.BcUnique.DensPull
theorem _root_.solution (a : Alt (1 + 1)) :
    dens (((Complex.I / 2) • (dz (Fin.last 1) * dzb (Fin.last 1))) * a) = dens (pull headIn a) := by
  have e1 : (Complex.I / 2) • (dz 0 * dzb 0 : Alt 1) = (vol 1 : Alt 1) := by
    rw [vol, Fin.prod_univ_one]; rfl
  have e2 : (Complex.I / 2) * dens (dz 0 * dzb 0 : Alt 1) = 1 := by
    rw [← dens_smul, e1, dens_vol]
  rw [smul_mul_assoc, dens_smul, ← wl, wl_mul_rho, wl, rho, AlgHom.comp_apply, dens_gen, map_mul, pull_fibL_last.1,
    pull_fibL_last.2, ← mul_assoc, e2, one_mul]
end GlobalTheory.BcUnique.DensPull
