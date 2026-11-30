-- Prove2me | Theorems.hex_16.hex_75.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_geN_shift
-- name    : Formalism.MainNotions.G.symbolGeneratorData.ph_geN_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:57:14.780175+00:00
-- url     : https://prove2.me/theorems/16753b23-d563-5f2d-b397-e9ba63c9975d
-- title:
--   symbol Generator Data: ph ge N shift
-- statement:
--   The symbol Generator Data construction uses the ph ge N shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/PhProdShift.lean#L16-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/PhProdShift.lean#L16-L36

import Definitions.hex_27.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeOldest
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
import Definitions.hex_41.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_PhProdShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.G.symbolGeneratorData.ph_geN_shift (hn : Even n') (x y t : ℤ) : geN F (x + n' * t) (y + n' * t) = geN F x y := by sorry
