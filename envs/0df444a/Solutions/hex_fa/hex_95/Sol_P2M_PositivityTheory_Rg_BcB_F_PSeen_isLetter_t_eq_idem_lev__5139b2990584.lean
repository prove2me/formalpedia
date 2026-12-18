-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_BcB_F_PSeen_isLetter_t_eq_idem_lev__5139b2990584
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:56:29.232528+00:00
-- url     : https://prove2.me/submissions/94cc05fe-061f-46ee-bd43-c22f9cce0fc7

import Definitions.hex_95.hex_c5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SeenTr
import Definitions.hex_f3.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_IsCompactMaximalPairPlace
import Definitions.hex_ae.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PLocComm
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
import Definitions.hex_e7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_IsHeckeSmul
import Theorems.hex_7f.hex_4c.Thm_PositivityTheory_Rg_BcB_F_PSeen_notGood
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_59.hex_e2.Thm_PositivityTheory_Rg_BcB_F_LocComm_generator_second_levi_position
import Theorems.hex_96.hex_5d.Thm_PositivityTheory_Rg_BcB_F_LocComm_lfStar_idem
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
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
open PositivityTheory.Rg.BcB.F.PSeen
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {n : ℕ} (d : LocData E n)
namespace PositivityTheory.Rg.BcB.F.PSeen
theorem _root_.solution {a : ℕ} {ha : a ≤ n} {L : LM d.kap a (n - a)} (hL : d.IsLetter a ha L) {w : Pl E}
    (hw : w ∈ d.B) : L.t w = idem (d.lev₂ a w) := by
  have hG := notGood d hw
  have gt : ∀ {L' : LM d.kap a (n - a)}, d.IsGen a ha L' → L'.t w = idem (d.lev₂ a w) := by
    intro L' hL'
    rcases LocComm.generator_second_levi_position d hL' w with h | ⟨h, -⟩
    · exact h
    · exact absurd h hG
  rcases hL with hg | ⟨L', hg, rfl⟩ | rfl | rfl
  · exact gt hg
  · show lfStar (L'.t w) = _
    rw [gt hg, LocComm.lfStar_idem]
  · rfl
  · rfl
end PositivityTheory.Rg.BcB.F.PSeen
