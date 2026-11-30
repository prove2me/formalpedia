-- Prove2me | Theorems.hex_0a.hex_a7.Thm_Formalism_MainNotions_LiftingTheory_hstr_ps_complete
-- name    : Formalism.MainNotions.LiftingTheory.hstr_ps_complete
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:14:31.850548+00:00
-- url     : https://prove2.me/theorems/0aa73e52-2878-5120-9661-0293c2fc6f8f
-- title:
--   Lifting Theory: hstr ps complete
-- statement:
--   The Lifting Theory construction uses the hstr ps complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3296-L3331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3296-L3331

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
open PowerSeries
variable {O : Type} [CommRing O]

theorem Formalism.MainNotions.LiftingTheory.hstr_ps_complete (ϖ : O) [IsAdicComplete (Ideal.span {ϖ}) O] :
    IsAdicComplete (Ideal.span {PowerSeries.C ϖ, PowerSeries.X}) (PowerSeries O) := by sorry
