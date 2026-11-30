-- Prove2me | Theorems.hex_43.hex_e7.Thm_Formalism_MainNotions_G_symbolGeneratorData_ge_N_inj
-- name    : Formalism.MainNotions.G.symbolGeneratorData.ge_N_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:41:45.966176+00:00
-- url     : https://prove2.me/theorems/43e7e1d2-576f-45ad-a1d2-8eb7c888bbf7
-- title:
--   symbol Generator Data: ge N inj
-- statement:
--   The symbol Generator Data construction uses the ge N inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/GeOldest.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/GeOldest.lean#L48-L53

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_27.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeOldest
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
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)

theorem Formalism.MainNotions.G.symbolGeneratorData.ge_N_inj {x y1 y2 : ℤ} (h1 : y1 < x) (h2 : y2 < x) (hT1 : posOf n' y1 ∈ F.TT) (hE1 : Even y1)
    (hT2 : posOf n' y2 ∈ F.TT) (hE2 : Even y2) (h : geN F x y1 = geN F x y2) : y1 = y2 := by sorry
