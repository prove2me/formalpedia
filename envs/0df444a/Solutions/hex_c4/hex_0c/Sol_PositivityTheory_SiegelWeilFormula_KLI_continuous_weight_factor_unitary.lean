-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KLI.continuous_weight_factor_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:59:31.817646+00:00
-- url     : https://prove2.me/submissions/cc255cb0-317a-460b-bbc5-be5b48f2117b

import Definitions.hex_11.hex_7e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LongWeylFunctional
import Definitions.hex_d2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_ContinuousWeightFactorUnitary
import Theorems.hex_9f.hex_95.Thm_PositivityTheory_SiegelWeilFormula_KLI_automorphy_first_det_ne_zero
import Theorems.hex_c3.hex_d3.Thm_PositivityTheory_SiegelWeilFormula_KLI_automorphy_second_det_ne_zero
import Theorems.hex_93.hex_31.Thm_PositivityTheory_SiegelWeilFormula_KLI_mR_cont
import Theorems.hex_57.hex_4a.Thm_PositivityTheory_SiegelWeilFormula_KLI_cont_blk
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.KLI
theorem _root_.solution (p q : ℕ) (e : ℤ) : Continuous (F0 (n := n) p q e) := by
  have h21 : Continuous fun g : GR n => (mR g).toBlocks₂₁ := (cont_blk Sum.inr Sum.inl).comp mR_cont
  have h22 : Continuous fun g : GR n => (mR g).toBlocks₂₂ := (cont_blk Sum.inr Sum.inr).comp mR_cont
  have hd : Continuous fun g : GR n => (mR g).det := mR_cont.matrix_det
  have hu1 : Continuous fun g : GR n => (u1 (mR g)).det := ((h21.const_smul Complex.I).add h22).matrix_det
  have hu2 : Continuous fun g : GR n => (u2 (mR g)).det := ((h21.const_smul Complex.I).neg.add h22).matrix_det
  refine (hd.zpow₀ e fun g => Or.inl (det_ne_of_inG g.2).ne_zero).mul ?_
  exact (hu1.zpow₀ _ fun g => Or.inl (automorphy_first_det_ne_zero g)).mul (hu2.zpow₀ _ fun g => Or.inl (automorphy_second_det_ne_zero g))
end PositivityTheory.SiegelWeilFormula.KLI
