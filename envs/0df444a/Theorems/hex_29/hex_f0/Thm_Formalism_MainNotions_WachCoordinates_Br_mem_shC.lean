-- Prove2me | Theorems.hex_29.hex_f0.Thm_Formalism_MainNotions_WachCoordinates_Br_mem_shC
-- name    : Formalism.MainNotions.WachCoordinates.Br.mem_shC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:43:37.999833+00:00
-- url     : https://prove2.me/theorems/29f05370-460a-43d6-8984-3433e11adcbb
-- title:
--   Br: mem sh C
-- statement:
--   The Br construction uses the mem sh C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcParametersShiftInvariant.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcParametersShiftInvariant.lean#L17-L23

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_07.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcParametersShiftInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {n : ℕ} (a : ZMod n)

theorem Formalism.MainNotions.WachCoordinates.Br.mem_shC {cuts : Finset (ZMod n)} {c : ZMod n} : c ∈ shC a cuts ↔ c - a ∈ cuts := by sorry
