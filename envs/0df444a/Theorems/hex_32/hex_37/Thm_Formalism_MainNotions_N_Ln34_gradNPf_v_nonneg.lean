-- Prove2me | Theorems.hex_32.hex_37.Thm_Formalism_MainNotions_N_Ln34_gradNPf_v_nonneg
-- name    : Formalism.MainNotions.N.Ln34.gradNPf_v_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:57:22.150671+00:00
-- url     : https://prove2.me/theorems/32371ece-dee2-45f2-a56d-b32cd0b3ab21
-- title:
--   Ln34: grad NPf v nonneg
-- statement:
--   The Ln34 construction uses the grad NPf v nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GradNPfC.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GradNPfC.lean#L13-L13

import Mathlib
import Definitions.hex_8d.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Finset
variable {L O : Type*} [Field L] [CommRing O] (v : AddValuation L (WithTop ℚ)) (ι : O →+* L)
  (hι : Function.Injective ι) (hR : ∀ x : L, 0 ≤ v x ↔ ∃ a : O, ι a = x)
include hR

theorem Formalism.MainNotions.N.Ln34.gradNPf_v_nonneg (a : O) : 0 ≤ v (ι a) := by sorry
