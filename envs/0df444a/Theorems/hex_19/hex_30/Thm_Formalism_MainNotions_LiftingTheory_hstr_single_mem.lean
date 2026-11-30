-- Prove2me | Theorems.hex_19.hex_30.Thm_Formalism_MainNotions_LiftingTheory_hstr_single_mem
-- name    : Formalism.MainNotions.LiftingTheory.hstr_single_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:16:07.88296+00:00
-- url     : https://prove2.me/theorems/1930cd0a-7af6-5b21-82d8-3297cd3f7382
-- title:
--   Lifting Theory: hstr single mem
-- statement:
--   The Lifting Theory construction uses the hstr single mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3386-L3396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3386-L3396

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
variable (O : Type) [CommRing O] (n p : ℕ)
variable {O n p}

theorem Formalism.MainNotions.LiftingTheory.hstr_single_mem (i : ZMod n) (k : ℕ) {r : PowerSeries O} (hr : r ∈ hstrI₀ O p ^ k) :
    (Pi.single i r : LetA O n) ∈ hstrI O n p ^ k := by sorry
