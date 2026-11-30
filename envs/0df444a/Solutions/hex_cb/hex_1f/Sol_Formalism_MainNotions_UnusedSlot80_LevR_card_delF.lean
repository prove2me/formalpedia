-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevR.card_delF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:41:22.257854+00:00
-- url     : https://prove2.me/submissions/64196f4d-62ad-47f3-9970-5ac5e74137e3

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Theorems.hex_36.hex_cb.Thm_Formalism_MainNotions_LiftingTheory_gen_one_crys
import Theorems.hex_68.hex_7e.Thm_Formalism_MainNotions_UnusedSlot80_finrank_K0_eq_one_of_le_Kur


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
namespace Formalism.MainNotions.UnusedSlot80.LevR
theorem _root_.solution (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F) (l : ℕ) [Fact l.Prime] (K LL : FinExt l)
    (hA : CaseA K LL) : ((HW l).W K 1 LL hA.2.2).DelF.card = l - 1 := by
  have : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  have hc := Formalism.MainNotions.LiftingTheory.gen_one_crys ((HW l).W K 1 LL hA.2.2)
  have hs : ((HW l).W K 1 LL hA.2.2).s = 1 := (HW l).W_s K 1 LL hA.2.2
  have hp : ((D.loc l).PD K).p ≠ 2 := by rw [(D.loc l).PD_p]; exact hA.2.1
  have h := ((h9 l K 1 LL hA.2.2 _ hc) hs hp).1
  rw [h, Formalism.MainNotions.UnusedSlot80.finrank_K0_eq_one_of_le_Kur hA.1, Nat.div_one, (D.loc l).PD_p]
end Formalism.MainNotions.UnusedSlot80.LevR
