-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.LocComm.comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:05:49.693252+00:00
-- url     : https://prove2.me/submissions/1a356eaa-b6c0-4d84-9d97-76dc4df4baa7

import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameL
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportTj
import Definitions.hex_ae.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PLocComm
import Theorems.hex_96.hex_5d.Thm_PositivityTheory_Rg_BcB_F_LocComm_lfStar_idem
import Theorems.hex_33.hex_69.Thm_P2M_PositivityTheory_Rg_BcB_F_LocComm_isOpen_levelSubgroup__9d87321d6206
import Theorems.hex_f4.hex_a6.Thm_PositivityTheory_Rg_BcB_F_LocComm_hecke_hc
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem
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
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
open PositivityTheory.Rg.BcB.F.LocComm
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {n : ℕ} (d : LocData E n)
namespace PositivityTheory.Rg.BcB.F.LocComm
theorem _root_.solution (h1 : IdemAlg) (h2 : SphComm) (hd : d.Ok) {a : ℕ} (ha : a ≤ n) {w : Pl E}
    {Lv : Subgroup (GLw a w × GLw (n - a) w)} (hLv : d.Good w → Lv = K2 a (n - a) w) {f g : LF a (n - a) w}
    (hf : Slot d a ha w Lv f) (hg : Slot d a ha w Lv g) :
    mconv f g = mconv g f ∧ mconv f (lfStar g) = mconv (lfStar g) f := by
  by_cases hw : d.Good w
  · obtain rfl := hLv hw
    have hI := h1 E a (n - a) w (K2 a (n - a) w) (isOpen_levelSubgroup' a (n - a) w) le_rfl
    have H : ∀ u, Slot d a ha w (K2 a (n - a) w) u → IsHecke (K2 a (n - a) w) u := by
      rintro u (rfl | ⟨-, k, rfl⟩)
      · exact hI.1
      · exact hecke_hc d hd ha hw k
    have Hf := H f hf
    have Hg := H g hg
    have Hg' : IsHecke (K2 a (n - a) w) (lfStar g) := ((hI.2.2 g Hg).2.2)
    exact ⟨h2 E a (n - a) w f g Hf Hg, h2 E a (n - a) w f _ Hf Hg'⟩
  · have e : ∀ u, Slot d a ha w Lv u → u = idem Lv := by
      rintro u (rfl | ⟨h, -⟩)
      · rfl
      · exact absurd h hw
    rw [e f hf, e g hg, lfStar_idem]
    exact ⟨rfl, rfl⟩
end PositivityTheory.Rg.BcB.F.LocComm
