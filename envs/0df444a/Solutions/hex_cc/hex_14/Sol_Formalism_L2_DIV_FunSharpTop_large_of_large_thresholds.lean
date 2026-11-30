-- Prove2me | solution 1 for Formalism.L2.DIV.FunSharpTop.large_of_large_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:08:42.4081+00:00
-- url     : https://prove2.me/submissions/a59f1fff-c3d8-4639-a7e3-643e5a527ae2

import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_ce.hex_23.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_SharpFunctions_MidExp
import Theorems.hex_b8.hex_cd.Thm_Formalism_L2_DIV_FunSharpTop_reExp_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.FunSharpTop
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk
namespace Formalism.L2.DIV.FunSharpTop
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} {K : TransportedAlt} {CH : ℝ} (h : Fm.Large (sharpThresholdTransform K) CH) :
    Fm.Large K (K.mid Fm.cOut) := by
  unfold FamP.Large at h ⊢
  obtain ⟨h1, -, h3, h4⟩ := h
  refine ⟨h1, trivial, fun c hc => ?_, fun c hc => ?_⟩
  · rcases List.mem_cons.1 hc with rfl | hc'
    · exact le_rfl
    · exact h3 c (List.mem_cons_of_mem _ hc')
  · have e := h4 c hc
    have e2 : (sharpThresholdTransform K).last (Fm.cOut ++ Fm.cMid CH) = K.last (Fm.cOut ++ Fm.cMid (K.mid Fm.cOut)) := by
      show K.last (reExp K.mid (Fm.cOut ++ Fm.cMid CH)) = _
      rw [reExp_eq]
    rw [e2] at e
    exact e
end Formalism.L2.DIV.FunSharpTop
