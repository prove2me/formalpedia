-- Prove2me | Theorems.hex_33.hex_80.Thm_Formalism_MainNotions_N_Ln34_AdicCompletionMax_isAdicComplete_max
-- name    : Formalism.MainNotions.N.Ln34.AdicCompletionMax.isAdicComplete_max
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:36:14.391677+00:00
-- url     : https://prove2.me/theorems/3380d41d-b70f-58bf-a7a4-22515f27b44f
-- title:
--   Adic Completion Max: is Adic Complete max
-- statement:
--   The Adic Completion Max construction uses the is Adic Complete max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/IsAdicCompleteMax.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/IsAdicCompleteMax.lean#L42-L46

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_IsAdicCompleteMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.AdicCompletionMax
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.N.Ln34.AdicCompletionMax.isAdicComplete_max {p : O} (hp0 : p ≠ 0) (hpm : p ∈ IsLocalRing.maximalIdeal O)
    [h : IsAdicComplete (Ideal.span {p}) O] : IsAdicComplete (IsLocalRing.maximalIdeal O) O := by sorry
