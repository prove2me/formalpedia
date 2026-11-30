-- Prove2me | Theorems.hex_30.hex_00.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_gA_rat
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.gA_rat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:27:29.673428+00:00
-- url     : https://prove2.me/theorems/300033b6-a53f-45b0-b04d-8aa86088eb93
-- title:
--   Pf: g A rat
-- statement:
--   The Pf construction uses the g A rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TsumRatTail.lean#L122-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TsumRatTail.lean#L122-L144

import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
import Definitions.hex_59.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TsumRatTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset

theorem Formalism.MainNotions.FormalGroupSystem.Pf.gA_rat {n' k1 : ℕ} (p t : ℕ) (hp : 2 ≤ p) (hn : 0 < n') (TT : Finset (Fin n'))
    (lam0 : Fin n' → Fin (k1 + 1) → ℤ) (w : ℕ → Fin n' → ℤ) (j : ℕ) : ∃ q : ℚ, gA p t TT lam0 w j = q := by sorry
