-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.HeightGrowth.le_exp_of_posLog_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:05:58.306896+00:00
-- url     : https://prove2.me/submissions/ef074a38-9092-4091-a07a-32abe994323c

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_79.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_LeftInv
import Definitions.hex_bb.hex_94.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Counting
import Definitions.hex_dd.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PGrowth
import Theorems.hex_b4.hex_f0.Thm_PositivityTheory_Rg_BcB_CG_HeightGrowth_exp_posLog
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.HeightGrowth
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.CG.HeightGrowth
theorem _root_.solution {y R : ℝ} (hy : 0 ≤ y) (hR : 0 ≤ R) (h : Real.posLog (y ^ 2) ≤ R) :
    y ≤ Real.exp R := by
  have h1 := exp_posLog (sq_nonneg y)
  have h2 : max 1 (y ^ 2) ≤ Real.exp R := h1 ▸ Real.exp_le_exp.2 h
  rcases le_or_gt y 1 with h3 | h3
  · exact h3.trans (Real.one_le_exp hR)
  · nlinarith [le_max_right 1 (y ^ 2)]
end PositivityTheory.Rg.BcB.CG.HeightGrowth
