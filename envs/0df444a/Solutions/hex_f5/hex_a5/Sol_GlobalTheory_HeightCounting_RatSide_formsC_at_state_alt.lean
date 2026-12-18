-- Prove2me | solution 1 for GlobalTheory.HeightCounting.RatSide.formsC_at_state_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T10:27:46.465465+00:00
-- url     : https://prove2.me/submissions/6d1e7fde-9040-4b93-bbd8-b915e37bc101

import Definitions.hex_77.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsCAtState
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_0b.hex_42.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SameGaloisLevelExists
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_27.hex_38.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_FormsCAtState
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ab.hex_0f.Thm_Formalism_FourierDecayAlt_P_NFx3_ks
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_db.hex_b2.Thm_Formalism_MainNotions_DIV_Ev_of_all
import Theorems.hex_f0.hex_a4.Thm_Formalism_MainNotions_Pk_EvD_of_all
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_f1.hex_b9.Thm_GlobalTheory_GoodLat_Obj_mkFull_of_tie
import Theorems.hex_ab.hex_f0.Thm_GlobalTheory_GoodLat_mkFull_of_tie
import Theorems.hex_b5.hex_46.Thm_GlobalTheory_HeightCounting_RatSide_formsC_of_full
import Theorems.hex_96.hex_2d.Thm_GlobalTheory_Mem_Top_Bl_StepW_of_all
import Theorems.hex_e9.hex_94.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_of_all
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.RecTie Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.RatSide
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.RatSide
namespace GlobalTheory.HeightCounting.RatSide
theorem _root_.solution : ∀ hL : _root_.UpperTheory.Zero.LLC.RecTExists, StepW Start fun K B f T w =>
    ∀ (P : Pre2 K w) (x : St P), _root_.GlobalTheory.HeightCounting.Up.SameGaloisLevel hL x → FormsC (SOf x) := by
  intro hL
  refine StepW.of_all fun K _ _ _ w _ _ _ P x _ => formsC_of_full _ fun j _ _ =>
    ⟨x.m.z.geo.fw.ks (idxOf _ j), GlobalTheory.GoodLat.Obj.mkFull_of_tie x.m.z.geo.fw (idxOf _ j)⟩
end GlobalTheory.HeightCounting.RatSide
