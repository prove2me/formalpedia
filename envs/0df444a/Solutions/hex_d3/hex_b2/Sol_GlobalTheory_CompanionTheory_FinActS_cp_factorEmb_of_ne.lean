-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinActS.cp_factorEmb_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T01:55:08.933005+00:00
-- url     : https://prove2.me/submissions/43de3b4c-5b31-4d8b-a034-bd167d3b57bd

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_87.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPairProjection
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_1b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsBisExtra
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfTwistConjugatePlace
import Definitions.hex_10.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLevelFacts
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_df.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyPcRatFMem
import Definitions.hex_83.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMapGLSpl
import Definitions.hex_55.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorEmbeddingsExist
import Theorems.hex_86.hex_5f.Thm_GlobalTheory_CompanionTheory_FinActS_component_localEmbedding_eq_one_of_ne
import Theorems.hex_2c.hex_40.Thm_GlobalTheory_CompanionTheory_FinActS_component_conj_localEmbedding_eq_one_of_ne
import Theorems.hex_c4.hex_09.Thm_GlobalTheory_CompanionTheory_FinLevelTw_thP_thP
import Theorems.hex_19.hex_dc.Thm_GlobalTheory_CompanionTheory_SuppFinTw_cPl_cPl
import Theorems.hex_62.hex_f9.Thm_GlobalTheory_CompanionTheory_SuppFinTw_conj_not_mem
import Theorems.hex_d7.hex_71.Thm_GlobalTheory_CompanionTheory_SuppFinTw_thP_thP
import Theorems.hex_ff.hex_a2.Thm_GlobalTheory_EulerTwU_cPl_cPl
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.FA
open scoped Classical
open GlobalTheory.CompanionTheory.FinActS
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinActS
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace GlobalTheory.CompanionTheory.FinActS
theorem _root_.solution {S : Set (Pl E)} (hS : IsSection S) (i j : Slot S) (m : GLw a i.pl × GLw b i.pl) (hij : i ≠ j) :
    j.cp a b (localEmb a b i m) = 1 := by
  rcases i with w | w <;> rcases j with v | v
  · exact component_localEmbedding_eq_one_of_ne (fun h => hij (congrArg Sum.inl (Subtype.ext h.symm))) m
  · refine component_conj_localEmbedding_eq_one_of_ne (fun h => ?_) m
    exact GlobalTheory.CompanionTheory.SuppFinTw.conj_not_mem hS v.2.1 v.2.2 (h ▸ w.2)
  · refine component_conj_localEmbedding_eq_one_of_ne (fun h => ?_) m
    refine GlobalTheory.CompanionTheory.SuppFinTw.conj_not_mem hS w.2.1 w.2.2 ?_
    have h' : GlobalTheory.EulerTw.cPl E v.1 = w.1 := h
    rw [← h', GlobalTheory.CompanionTheory.SuppFinTw.cPl_cPl]
    exact v.2
  · change atW v.1 (thP E a b (thP E a b (localization₂ a b w.1 m))) = 1
    rw [GlobalTheory.CompanionTheory.FinLevelTw.thP_thP]
    exact component_localEmbedding_eq_one_of_ne (fun h => hij (congrArg Sum.inr (Subtype.ext h.symm))) m
end GlobalTheory.CompanionTheory.FinActS
