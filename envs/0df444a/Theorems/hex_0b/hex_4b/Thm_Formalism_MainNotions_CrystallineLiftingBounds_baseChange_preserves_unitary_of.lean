-- Prove2me | Theorems.hex_0b.hex_4b.Thm_Formalism_MainNotions_CrystallineLiftingBounds_baseChange_preserves_unitary_of
-- name    : Formalism.MainNotions.CrystallineLiftingBounds.baseChange_preserves_unitary_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:15:24.79793+00:00
-- url     : https://prove2.me/theorems/0b4bbdb1-8822-501c-a84a-e123c3cdca8b
-- title:
--   Crystalline Lifting Bounds: base Change preserves unitary of
-- statement:
--   The Crystalline Lifting Bounds construction uses the base Change preserves unitary of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3913-L3914
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3913-L3914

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
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingBounds
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations

theorem Formalism.MainNotions.CrystallineLiftingBounds.baseChange_preserves_unitary_of (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (h2 : adm2 D HW F) (h9 : adm9 D HW F) (h16 : adm16 D HW F) : Conclusion1 D HW F := by sorry
