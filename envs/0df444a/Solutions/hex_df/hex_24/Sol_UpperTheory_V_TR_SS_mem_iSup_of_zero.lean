-- Prove2me | solution 1 for UpperTheory.V.TR.SS.mem_iSup_of_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:17:29.101108+00:00
-- url     : https://prove2.me/submissions/2ee94617-824b-4e5e-a2fb-f69979c3ec7d

import Mathlib
import Definitions.hex_04.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CuspSemisimpleReal
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_05.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalTwists_Reduce
import Theorems.hex_99.hex_7b.Thm_UpperTheory_V_TR_SS_le_sSup_minimal
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.Mem.Chr.CharModel
open UpperTheory UpperTheory.V UpperTheory.V.TR UpperTheory.V.TR.SS
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {a : ℕ}
namespace UpperTheory.V.TR.SS
theorem _root_.solution (h : ZeroCompl F a) {φ : Sm F a} (h1 : IsCuspForm φ) (h2 : lie F a (oneL F a) φ = 0) :
    φ ∈ ⨆ π : CuspSub F a, π.V := by
  obtain ⟨C, hm, hm', hs, hc⟩ := h
  refine (le_sSup_minimal act C hs hc).trans (sSup_le ?_) (hm' φ h1 h2)
  rintro V ⟨h3, h4, h5, h6⟩
  exact le_iSup (fun π : CuspSub F a => π.V) ⟨V, fun ψ hψ => hm ψ (h3 hψ), h4, h5, h6⟩
end UpperTheory.V.TR.SS
