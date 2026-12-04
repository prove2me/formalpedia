-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.lev0MprL_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:14:43.623377+00:00
-- url     : https://prove2.me/submissions/5a51d0a0-143a-4739-99c1-9e4d4edb8803

import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_67.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelSeriesFirstFactorOrderOne
import Theorems.hex_c7.hex_56.Thm_Formalism_MainNotions_UnusedSlot80_LevM_lev0Mpr_of
import Theorems.hex_30.hex_83.Thm_Formalism_MainNotions_UnusedSlot80_LevC_Ctx_hCA
import Theorems.hex_02.hex_34.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_ctx_of
import Theorems.hex_ac.hex_f0.Thm_Formalism_MainNotions_UnusedSlot80_ctx_of
import Theorems.hex_c8.hex_f5.Thm_Formalism_MainNotions_UnusedSlot80_levETie_of
import Theorems.hex_ad.hex_57.Thm_Formalism_MainNotions_UnusedSlot80_neZero_finrank_max_unramified


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (h : AdmArcA D HW F Cm)
    (hMC : ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hG : Good K 1 LL), CaseA K LL → 5 ≤ l →
      haveI := neZero_finrank_max_unramified K
      Formalism.MainNotions.N.Pv.LocalLengthBound.MemCrit ((HW l).W K 1 LL hG)) : LevelZeroModPRefinedLocal D HW := by
  intro l _ K LL hG hCA h5l A hA c' hc' T hT d b sol hb e
  have := neZero_finrank_max_unramified K
  have C := ctx_of D HW F Cm h l K LL hG hCA h5l
  have h4 := h.2.1
  exact LevM.lev0Mpr_of C (levETie_of D HW F Cm h4 l K LL hG) ((Cm l).C K 1 LL hG).tie.levB_mem
    (hMC l K LL hG hCA h5l) A hA c' hc' T hT b sol hb e
end Formalism.MainNotions.UnusedSlot80
