-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.B3.PLocWord.hgGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T01:28:31.449719+00:00
-- url     : https://prove2.me/submissions/8a555b3b-59c8-48a8-9096-17dc708a646e

import Definitions.hex_b0.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_WordFrameBounds_WordIdAt
import Definitions.hex_ec.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_Imports
import Definitions.hex_76.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_DoubleSumFinprodFactor
import Definitions.hex_23.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_WordFrameBounds_PLocWord
import Theorems.hex_83.hex_03.Thm_PositivityTheory_Rg_BcB_F_B3_PLocWord_hgEL
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c5.hex_78.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B3
import Theorems.hex_4c.hex_6d.Thm_GlobalTheory_CompanionTheory_CptSobProof_Van_rw
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_78.hex_6d.Thm_P2M_PositivityTheory_Rg_BcB_F_LocComm_lev__good_7c92db9ea310
import Theorems.hex_71.hex_45.Thm_PositivityTheory_Rg_BcB_F_LocComm_gen_m
import Theorems.hex_53.hex_2e.Thm_PositivityTheory_Rg_BcB_F_LocComm_generator_first_levi_position
import Theorems.hex_59.hex_e2.Thm_PositivityTheory_Rg_BcB_F_LocComm_generator_second_levi_position
import Theorems.hex_f4.hex_a6.Thm_PositivityTheory_Rg_BcB_F_LocComm_hecke_hc
import Theorems.hex_cf.hex_08.Thm_PositivityTheory_Rg_BcB_F_LocComm_lev_good
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcN.F2
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.B3
attribute [local instance] borelG borelF borelA GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory.Rg.BcB.F.B3.PLocWord
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (d : LocData E n)
namespace PositivityTheory.Rg.BcB.F.B3.PLocWord
theorem _root_.solution (hd : d.Ok) {a : ℕ} (ha : a ≤ n) {L : LM d.kap a (n - a)} (hL : d.IsGen a ha L) : HG d a L := by
  refine ⟨fun w hw x y => ?_, fun w _ => ?_, fun w => ?_⟩
  · rw [LocComm.gen_m d hL]
    exact (hgEL d hd ha).1 w hw x y
  · rcases LocComm.generator_first_levi_position d hL w with h | ⟨hg, k, h⟩
    · rw [h]; exact (idA d hd ha w).1
    · rw [h, LocComm.lev_good d hg]; exact LocComm.hecke_hc d hd ha hg k
  · rcases LocComm.generator_second_levi_position d hL w with h | ⟨hg, k, h⟩
    · rw [h]; exact (idB d hd ha w).1
    · rw [h, LocComm.lev₂_good d hg]; exact LocComm.hecke_hc d hd ha hg k
end PositivityTheory.Rg.BcB.F.B3.PLocWord
