-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.levETie_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:49:58.318597+00:00
-- url     : https://prove2.me/submissions/3a385d4b-5a57-4c68-82f3-99132ec5d182

import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MembershipCriterionOfLevelZero
import Definitions.hex_30.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemOfExp
import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Theorems.hex_d6.hex_88.Thm_Formalism_MainNotions_UnusedSlot80_LevE_hneg_of
import Theorems.hex_9d.hex_4d.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevE_h__of_9e5eea8bcbd7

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
    (h4 : Formalism.MainNotions.DeltaInvariantLattices.p4L D.loc HW D.locA F Cm) (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hG : Good K 1 LL) :
    LevE.Comparison₂ ((HW l).W K 1 LL hG) ((Cm l).C K 1 LL hG).tie.levB :=
  ⟨((Cm l).C K 1 LL hG).tie.levN_eq, ((Cm l).C K 1 LL hG).tie.levB_supp, ((Cm l).C K 1 LL hG).tie.cmp_eq,
    LevE.hΓ_of ((Cm l).C K 1 LL hG).tie.levB_Γ, ((Cm l).C K 1 LL hG).tie.levB_φ,
    ((Cm l).C K 1 LL hG).tie.lev_φ,
    LevE.hneg_of ((HW l).W_s K 1 LL hG) (h4 l K 1 LL hG) ((Cm l).C K 1 LL hG).tie.levN_eq⟩
end Formalism.MainNotions.UnusedSlot80
