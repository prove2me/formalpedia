-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MatchId.matchLMIdOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T22:51:10.470531+00:00
-- url     : https://prove2.me/submissions/3f4bbb16-ab55-46bd-8927-30bded89df48

import Mathlib
import Definitions.hex_55.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_MatchLM
import Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportTj
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Definitions.hex_20.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingIdentityOf
import Theorems.hex_f8.hex_27.Thm_GlobalTheory_CompanionTheory_MatchId_eqv_eL
import Theorems.hex_1b.hex_e1.Thm_GlobalTheory_CompanionTheory_MatchId_eqv_fixL
import Theorems.hex_00.hex_1a.Thm_GlobalTheory_CompanionTheory_MatchId_eqv_betaL
import Theorems.hex_8f.hex_a8.Thm_GlobalTheory_CompanionTheory_MatchId_eqv_hL
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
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
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchId
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.MatchId
theorem _root_.solution : PositivityTheory.Rg.BcB.F.MLM.MatchLMIdOf := by
  intro hI hLoc E _ _ _ n d hd a ha L hL
  rcases hL with rfl | rfl | rfl | ⟨w, k, intersection_update_fsHerm_neg_one, hG, rfl⟩
  · exact eqv_betaL hI (fun d hd a ha => ⟨(hLoc E n d hd a ha).1, (hLoc E n d hd a ha).2.1⟩) hd ha
  · exact eqv_fixL hI hd ha
  · exact eqv_eL hI hd ha
  · exact eqv_hL hI hd ha hG k intersection_update_fsHerm_neg_one
end GlobalTheory.CompanionTheory.MatchId
