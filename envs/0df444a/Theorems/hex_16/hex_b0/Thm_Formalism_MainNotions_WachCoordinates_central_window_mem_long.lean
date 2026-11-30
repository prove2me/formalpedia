-- Prove2me | Theorems.hex_16.hex_b0.Thm_Formalism_MainNotions_WachCoordinates_central_window_mem_long
-- name    : Formalism.MainNotions.WachCoordinates.central_window_mem_long
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:10:19.739997+00:00
-- url     : https://prove2.me/theorems/16b089b2-cb44-50e8-a9cc-1e214116dd26
-- title:
--   Wach Coordinates: central window mem long
-- statement:
--   The Wach Coordinates construction uses the central window mem long property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L194-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L194-L198

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.ExponentWindows (Kind)

theorem Formalism.MainNotions.WachCoordinates.central_window_mem_long (g G η h : ℕ) (hG : G ≤ g) (hη : η ≤ g) (hgh : g ≤ h) :
    Finset.Ico (-(max G η : ℕ) - (g : ℤ)) (-(max G η : ℕ) - (g : ℤ) + (2 * max G η + g : ℕ)) ∈
      wins g h := by sorry
