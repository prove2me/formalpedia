-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.lev0MpL_of_from
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:47:24.01927+00:00
-- url     : https://prove2.me/submissions/5e30a0cc-65d2-4651-abef-2acb765b6620

import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_b7.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_StrictSesLetter
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_f9.hex_9f.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelZeroMembershipOfHorizontal
import Definitions.hex_43.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPrimOfGood
import Theorems.hex_1f.hex_e1.Thm_Formalism_MainNotions_UnusedSlot80_exists_prim_of_good
import Theorems.hex_30.hex_83.Thm_Formalism_MainNotions_UnusedSlot80_LevC_Ctx_hCA
import Theorems.hex_27.hex_88.Thm_Formalism_MainNotions_UnusedSlot80_LevE_expFrame0_of
import Theorems.hex_6f.hex_a1.Thm_Formalism_MainNotions_UnusedSlot80_LevE_expNoNeg0_of
import Theorems.hex_02.hex_34.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_ctx_of
import Theorems.hex_cf.hex_47.Thm_Formalism_MainNotions_UnusedSlot80_Strict_p4YL
import Theorems.hex_ac.hex_f0.Thm_Formalism_MainNotions_UnusedSlot80_ctx_of
import Theorems.hex_c7.hex_ee.Thm_Formalism_MainNotions_UnusedSlot80_levCoeff_of_pt
import Theorems.hex_c8.hex_f5.Thm_Formalism_MainNotions_UnusedSlot80_levETie_of
import Theorems.hex_ad.hex_57.Thm_Formalism_MainNotions_UnusedSlot80_neZero_finrank_max_unramified
import Theorems.hex_47.hex_36.Thm_Formalism_MainNotions_UnusedSlot80_points_exist_of_ring_condition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (hAdm : AdmArcA D HW F Cm) (h4 : Formalism.MainNotions.DeltaInvariantLattices.P4 D HW F Cm) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F)
    (hW : ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hG : Good K 1 LL), CaseA K LL → 5 ≤ l →
      haveI := neZero_finrank_max_unramified K
      Crit0.LevelMapsCompatible ((HW l).W K 1 LL hG) ((Cm l).C K 1 LL hG).tie.levB) :
    LevelZeroModPLocal D HW := by
  intro l _ K LL hG hCA h5l A hA c' hc' T hT d b sol hb e
  have := neZero_finrank_max_unramified K
  have C := ctx_of D HW F Cm hAdm l K LL hG hCA h5l
  have Ti := levETie_of D HW F Cm h4 l K LL hG
  have E1 := LevE.expFrame0_of Ti C.hs C.hR C.hp0 C.h5 C.hH C.hCA
  have E2 := LevE.expNoNeg0_of Ti C.hs C.hR C.hp0 C.h5
  have h4' := Strict.p4YL D HW F (levCoeff_of_pt D HW F Cm h4 (points_exist_of_ring_condition D HW F h9)) l K LL hG hCA h5l
  obtain ⟨ζ, hζ⟩ := exists_prim_of_good D hG
  have hζ' : ∃ ζ : ↥LL.1, IsPrimitiveRoot ζ ((D.loc l).PD K).p := ⟨ζ, by rw [(D.loc l).PD_p]; exact hζ⟩
  exact hW l K LL hG hCA h5l C Ti E1 E2 h4' hζ' A hA c' hc' T hT b sol hb e
end Formalism.MainNotions.UnusedSlot80
