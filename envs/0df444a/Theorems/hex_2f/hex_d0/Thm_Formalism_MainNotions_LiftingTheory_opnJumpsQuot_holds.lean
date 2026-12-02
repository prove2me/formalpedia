-- Prove2me | Theorems.hex_2f.hex_d0.Thm_Formalism_MainNotions_LiftingTheory_opnJumpsQuot_holds
-- name    : Formalism.MainNotions.LiftingTheory.opnJumpsQuot_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:19:00.783245+00:00
-- url     : https://prove2.me/theorems/2fd0663c-1fdd-586c-be41-f7bdfdabadd2
-- title:
--   Lifting Theory: opn Jumps Quot holds
-- statement:
--   The Lifting Theory construction uses the opn Jumps Quot holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L4815-L4816
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L4815-L4816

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

theorem Formalism.MainNotions.LiftingTheory.opnJumpsQuot_holds (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (a22 : adm22 D HW F) (a23 : adm23 D HW F) : opnJumpsQuot D HW F := by sorry
