-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LFixW.offM_of_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T09:48:23.83307+00:00
-- url     : https://prove2.me/submissions/f1cfd6ef-24aa-431d-b518-0d075588ee94

import Definitions.hex_e4.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWA
import Definitions.hex_a8.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixThA
import Definitions.hex_cc.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeOfLevelClass
import Definitions.hex_ee.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWE
import Theorems.hex_3d.hex_20.Thm_PositivityTheory_Rg_Rsw_L_LFixW_block_matrix_apply_inl_inr_alt
import Theorems.hex_16.hex_e3.Thm_PositivityTheory_Rg_Rsw_L_LFixW_one_lr
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bb.hex_6f.Thm_PositivityTheory_Rg_Rsw_L_LFixTh_kOff_at
import Theorems.hex_f2.hex_07.Thm_PositivityTheory_Rg_Rsw_L_LFixTh_kOff_inf
import Theorems.hex_eb.hex_06.Thm_PositivityTheory_Rg_Rsw_L_LFixTh_kOff_int
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open scoped Matrix NNReal TensorProduct
open IsDedekindDomain NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.AdelicU
  GlobalTheory.MixModel GlobalTheory.StdUnn GlobalTheory.Doubling Filter MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LFixW
variable {D : D7} {n : ℕ}
variable {S : Finset (Pl D)}
namespace PositivityTheory.Rg.Rsw.L.LFixW
theorem _root_.solution {g : G D n} (hg : g ∈ KOff D n S) {b : Mx D n n} (hb : mat g = blk4 1 b 0 1) : OffM S b := by
  intro i j
  have e : b i j = mat g (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) := by rw [hb, block_matrix_apply_inl_inr_alt]
  refine ⟨fun w => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [e, LFixTh.kOff_inf hg, one_lr]
  · rw [e, LFixTh.kOff_at hg hv, one_lr]
  · rw [e]; exact (LFixTh.kOff_int hg hv _ _).1
end PositivityTheory.Rg.Rsw.L.LFixW
