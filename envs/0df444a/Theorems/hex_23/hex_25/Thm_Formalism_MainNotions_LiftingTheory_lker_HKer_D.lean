-- Prove2me | Theorems.hex_23.hex_25.Thm_Formalism_MainNotions_LiftingTheory_lker_HKer_D
-- name    : Formalism.MainNotions.LiftingTheory.lker_HKer_D
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:14:19.671271+00:00
-- url     : https://prove2.me/theorems/232594fd-65cb-5e6d-96f1-1a3441760748
-- title:
--   Lifting Theory: lker HKer D
-- statement:
--   The Lifting Theory construction uses the lker HKer D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L2945-L2948
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L2945-L2948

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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct

theorem Formalism.MainNotions.LiftingTheory.lker_HKer_D (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (a22 : Formalism.MainNotions.CrystallineLiftingBounds.adm22 D HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l)
    (s : ℕ) (LL : FinExt l) (h : Good K s LL) : liftb_HKer ((HW l).W K s LL h) := by sorry
