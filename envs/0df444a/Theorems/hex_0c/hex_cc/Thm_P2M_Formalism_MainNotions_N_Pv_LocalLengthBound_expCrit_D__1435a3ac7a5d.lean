-- Prove2me | Theorems.hex_0c.hex_cc.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_expCrit_D__1435a3ac7a5d
-- name    : P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_expCrit_D__1435a3ac7a5d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:28:51.666603+00:00
-- url     : https://prove2.me/theorems/0ccc5736-f47d-5851-b74f-cfba784d775e
-- title:
--   P2 M Formalism Main Notions N Pv Local Length Bound exp Crit D  1435a3ac7a5d: P2 M Formalism Main Notions N Pv Local Length Bound exp Crit D  1435a3ac7a5d
-- statement:
--   The P2 M Formalism Main Notions N Pv Local Length Bound exp Crit D  1435a3ac7a5d construction uses the P2 M Formalism Main Notions N Pv Local Length Bound exp Crit D  1435a3ac7a5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/IsAdicCompleteOfLe.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/IsAdicCompleteOfLe.lean#L60-L67

import Mathlib
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_2b.hex_0a.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LMemMaxOL
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_expCrit_D__1435a3ac7a5d (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (CR CA CB CK : ℝ) (hA : Formalism.MainNotions.RamifiedCoefficientChains.admitted D HW F Cm CR CA CB CK)
    (hL : Formalism.MainNotions.UnusedSlot80.LevCoeff D HW F)
    (hB : ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hg : Good K 1 LL)
      [NeZero (Module.finrank ℚ_[l] ↥(K0 K))], Formalism.MainNotions.RamifiedCoefficientChains.Sh.BasTool ((HW l).W K 1 LL hg)) :
    Formalism.MainNotions.WachCoordinates.AtCaseA fun l _ K LL h => Formalism.MainNotions.RamifiedCoefficientChains.Sh.ExpCrit ((HW l).W K 1 LL h.2.2) := by sorry

alias «Formalism».«MainNotions».«N».«Pv».«LocalLengthBound».«expCrit_D'» := P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_expCrit_D__1435a3ac7a5d
