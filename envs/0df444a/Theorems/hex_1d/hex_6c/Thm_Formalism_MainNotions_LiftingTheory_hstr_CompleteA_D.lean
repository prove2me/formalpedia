-- Prove2me | Theorems.hex_1d.hex_6c.Thm_Formalism_MainNotions_LiftingTheory_hstr_CompleteA_D
-- name    : Formalism.MainNotions.LiftingTheory.hstr_CompleteA_D
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:15:36.849355+00:00
-- url     : https://prove2.me/theorems/1d6c35dc-c558-5b79-a36e-a9b74caca38f
-- title:
--   Lifting Theory: hstr Complete A D
-- statement:
--   The Lifting Theory construction uses the hstr Complete A D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3892-L3902
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3892-L3902

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.LiftingTheory.hstr_CompleteA_D (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (a9 : adm9 D HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ)
    (LL : FinExt l) (h : Good K s LL) (hA : CaseA ((HW l).W K s LL h))
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (hT : IsCrys ((D.loc l).PD K) T.ρ) :
    lifta_Complete ((HW l).W K s LL h) T := by sorry
